#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <vector>
#include <cstdlib>
#include "bdd/cudd/cudd.h"
#include <functional>
#include <string>
#include "sat/cnf/cnf.h"

// As specified in the PA2 handout (Hint 4).
extern "C" {
    Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}
static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTT(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlEnum(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(
    Abc_Frame_t* pAbc,
    int argc,
    char** argv);
void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTT, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_enum", Lsv_CommandKlEnum, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
  Cmd_CommandAdd(
      pAbc,
      "LSV",
      "lsv_cut_bddsize",
      Lsv_CommandCutBddSize,
      0);
}

void destroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer); }
} lsvPackageRegistrationManager;

void Lsv_NtkPrintNodes(Abc_Ntk_t* pNtk) {
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    printf("Object Id = %d, name = %s\n", Abc_ObjId(pObj), Abc_ObjName(pObj));
    Abc_Obj_t* pFanin;
    int j;
    Abc_ObjForEachFanin(pObj, pFanin, j) {
      printf("  Fanin-%d: Id = %d, name = %s\n", j, Abc_ObjId(pFanin),
             Abc_ObjName(pFanin));
    }
    if (Abc_NtkHasSop(pNtk)) {
      printf("The SOP of this node:\n%s", (char*)pObj->pData);
    }
  }
}

int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
    switch (c) {
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  Lsv_NtkPrintNodes(pNtk);
  return 0;
usage:
  Abc_Print(-2, "usage: lsv_print_nodes [-h]\n");
  Abc_Print(-2, "\t        prints the nodes in the network\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
struct LsvCut {
  std::vector<int> leaves;
};

struct LsvCutLess {
  bool operator()(const LsvCut& a, const LsvCut& b) const {
    return a.leaves < b.leaves;
  }
};

static bool Lsv_MergeCuts(
    const LsvCut& a,
    const LsvCut& b,
    int k,
    LsvCut& result) {

  result.leaves.clear();

  size_t i = 0;
  size_t j = 0;

  while (i < a.leaves.size() || j < b.leaves.size()) {
    int value;

    if (j >= b.leaves.size()) {
      value = a.leaves[i++];
    }
    else if (i >= a.leaves.size()) {
      value = b.leaves[j++];
    }
    else if (a.leaves[i] < b.leaves[j]) {
      value = a.leaves[i++];
    }
    else if (b.leaves[j] < a.leaves[i]) {
      value = b.leaves[j++];
    }
    else {
      value = a.leaves[i];
      ++i;
      ++j;
    }

    result.leaves.push_back(value);

    if ((int)result.leaves.size() > k)
      return false;
  }

  return true;
}

static int Lsv_EvalCut(
    Abc_Obj_t* pObj,
    const std::map<int, int>& leafValue,
    std::map<int, int>& memo) {

  int id = Abc_ObjId(pObj);

  auto it = leafValue.find(id);
  if (it != leafValue.end())
    return it->second;

  if (pObj == Abc_AigConst1(pObj->pNtk))
    return 1;

  if (Abc_ObjIsPi(pObj))
    return 0;

  auto m = memo.find(id);
  if (m != memo.end())
    return m->second;

  Abc_Obj_t* f0 = Abc_ObjFanin0(pObj);
  Abc_Obj_t* f1 = Abc_ObjFanin1(pObj);

  int v0 = Lsv_EvalCut(f0, leafValue, memo);
  int v1 = Lsv_EvalCut(f1, leafValue, memo);

  if (Abc_ObjFaninC0(pObj))
    v0 = !v0;

  if (Abc_ObjFaninC1(pObj))
    v1 = !v1;

  int value = v0 & v1;

  memo[id] = value;
  return value;
}

static uint64_t Lsv_TruthTable(
    Abc_Obj_t* pRoot,
    const LsvCut& cut) {

  int n = (int)cut.leaves.size();
  int count = 1 << n;

  uint64_t truth = 0;

  for (int assignment = 0; assignment < count; ++assignment) {

    std::map<int, int> leafValue;

    for (int i = 0; i < n; ++i) {
      int bit = (assignment >> (n - 1 - i)) & 1;
      leafValue[cut.leaves[i]] = bit;
    }

    std::map<int, int> memo;

    int value =
        Lsv_EvalCut(pRoot, leafValue, memo);

    if (value)
      truth |= (uint64_t(1) << assignment);
  }

  return truth;
}

static void Lsv_PrintCuts(
    Abc_Ntk_t* pNtk,
    int k) {

  std::map<int, std::vector<LsvCut> > allCuts;

  Abc_Obj_t* pObj;
  int i;

  Abc_NtkForEachPi(pNtk, pObj, i) {

    LsvCut cut;
    cut.leaves.push_back(Abc_ObjId(pObj));

    allCuts[Abc_ObjId(pObj)].push_back(cut);
  }

  Abc_NtkForEachNode(pNtk, pObj, i) {

    int nodeId = Abc_ObjId(pObj);

    std::set<LsvCut, LsvCutLess> uniqueCuts;

    LsvCut trivial;
    trivial.leaves.push_back(nodeId);
    uniqueCuts.insert(trivial);

    Abc_Obj_t* f0 = Abc_ObjFanin0(pObj);
    Abc_Obj_t* f1 = Abc_ObjFanin1(pObj);

    int id0 = Abc_ObjId(f0);
    int id1 = Abc_ObjId(f1);

    const std::vector<LsvCut>& cuts0 = allCuts[id0];
    const std::vector<LsvCut>& cuts1 = allCuts[id1];

    for (const auto& c0 : cuts0) {
      for (const auto& c1 : cuts1) {

        LsvCut merged;

        if (Lsv_MergeCuts(c0, c1, k, merged))
          uniqueCuts.insert(merged);
      }
    }

    std::vector<LsvCut>& nodeCuts = allCuts[nodeId];

    nodeCuts.push_back(trivial);

    for (const auto& cut : uniqueCuts) {

      if (cut.leaves.size() == 1 &&
          cut.leaves[0] == nodeId)
        continue;

      nodeCuts.push_back(cut);
    }

    for (const auto& cut : nodeCuts) {

      uint64_t truth =
          Lsv_TruthTable(pObj, cut);

      printf("%d: ", nodeId);

      for (size_t j = 0; j < cut.leaves.size(); ++j) {
        if (j)
          printf(" ");

        printf("%d", cut.leaves[j]);
      }

      printf(": %llX\n",
             (unsigned long long)truth);
    }
  }
}

static int Lsv_CommandCutTT(
    Abc_Frame_t* pAbc,
    int argc,
    char** argv) {

  if (argc != 2) {
    Abc_Print(-2, "usage: lsv_cut_tt <k>\n");
    return 1;
  }

  int k = atoi(argv[1]);

  if (k < 2 || k > 6) {
    Abc_Print(-1, "k must be between 2 and 6.\n");
    return 1;
  }

  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);

  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }

  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Please run strash first.\n");
    return 1;
  }

  Lsv_PrintCuts(pNtk, k);

  return 0;
}

static void Lsv_ComputeCutsForBdd(
    Abc_Ntk_t* pNtk,
    int k,
    std::map<int, std::vector<LsvCut> >& allCuts) {

  Abc_Obj_t* pObj;
  int i;


  
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);

  if (pConst1 != nullptr) {
    LsvCut emptyCut;
    allCuts[Abc_ObjId(pConst1)].push_back(emptyCut);
  }


  
  Abc_NtkForEachPi(pNtk, pObj, i) {

    LsvCut cut;

    cut.leaves.push_back(
        Abc_ObjId(pObj));

    allCuts[Abc_ObjId(pObj)]
        .push_back(cut);
  }


  
  Abc_NtkForEachNode(pNtk, pObj, i) {

    int nodeId =
        Abc_ObjId(pObj);

    std::set<LsvCut, LsvCutLess> uniqueCuts;


    /* trivial cut {node} */
    LsvCut trivial;

    trivial.leaves.push_back(nodeId);

    uniqueCuts.insert(trivial);


    Abc_Obj_t* f0 =
        Abc_ObjFanin0(pObj);

    Abc_Obj_t* f1 =
        Abc_ObjFanin1(pObj);


    int id0 =
        Abc_ObjId(f0);

    int id1 =
        Abc_ObjId(f1);


    const std::vector<LsvCut>& cuts0 =
        allCuts[id0];

    const std::vector<LsvCut>& cuts1 =
        allCuts[id1];


    for (const auto& c0 : cuts0) {

      for (const auto& c1 : cuts1) {

        LsvCut merged;

        if (Lsv_MergeCuts(
                c0,
                c1,
                k,
                merged)) {

          uniqueCuts.insert(merged);
        }
      }
    }


    std::vector<LsvCut>& nodeCuts =
        allCuts[nodeId];


    
    nodeCuts.push_back(trivial);


    for (const auto& cut : uniqueCuts) {

      if (cut.leaves.size() == 1 &&
          cut.leaves[0] == nodeId) {

        continue;
      }

      nodeCuts.push_back(cut);
    }
  }
}



static DdNode* Lsv_BuildCutBdd(
    Abc_Obj_t* pRoot,
    const LsvCut& cut,
    DdManager* dd,
    std::map<int, DdNode*>& memo) {

  
  for (size_t i = 0;
       i < cut.leaves.size();
       ++i) {

    int nodeId =
        cut.leaves[i];

    DdNode* var =
        Cudd_bddIthVar(
            dd,
            (int)i);

    Cudd_Ref(var);

    memo[nodeId] = var;
  }


  std::function<DdNode*(Abc_Obj_t*)> build =
      [&](Abc_Obj_t* pObj) -> DdNode* {

    int id =
        Abc_ObjId(pObj);


    /* stop at cut leaf */
    auto it =
        memo.find(id);

    if (it != memo.end())
      return it->second;


    /* ABC AIG constant is constant-1 */
    if (pObj == Abc_AigConst1(pObj->pNtk)) {

      DdNode* one =
          Cudd_ReadOne(dd);

      Cudd_Ref(one);

      memo[id] = one;

      return one;
    }


    
    if (Abc_ObjIsPi(pObj)) {

      fprintf(
          stderr,
          "Error: reached PI %d "
          "outside cut leaves\n",
          id);

      DdNode* zero =
          Cudd_ReadLogicZero(dd);

      Cudd_Ref(zero);

      memo[id] = zero;

      return zero;
    }


    Abc_Obj_t* f0 =
        Abc_ObjFanin0(pObj);

    Abc_Obj_t* f1 =
        Abc_ObjFanin1(pObj);


    DdNode* bdd0 =
        build(f0);

    DdNode* bdd1 =
        build(f1);


    
    DdNode* effective0 =
        Abc_ObjFaninC0(pObj)
            ? Cudd_Not(bdd0)
            : bdd0;

    DdNode* effective1 =
        Abc_ObjFaninC1(pObj)
            ? Cudd_Not(bdd1)
            : bdd1;


    DdNode* result =
        Cudd_bddAnd(
            dd,
            effective0,
            effective1);

    Cudd_Ref(result);


    memo[id] = result;

    return result;
  };


  return build(pRoot);
}



static void Lsv_PrintCutBddSizes(
    Abc_Ntk_t* pNtk,
    int k) {

  std::map<int, std::vector<LsvCut> >
      allCuts;


  Lsv_ComputeCutsForBdd(
      pNtk,
      k,
      allCuts);


  Abc_Obj_t* pObj;
  int i;


  
  Abc_NtkForEachNode(pNtk, pObj, i) {

    int nodeId =
        Abc_ObjId(pObj);


    const std::vector<LsvCut>& cuts =
        allCuts[nodeId];


    for (const auto& cut : cuts) {

      DdManager* dd =
          Cudd_Init(
              0,
              0,
              CUDD_UNIQUE_SLOTS,
              CUDD_CACHE_SLOTS,
              0);


      std::map<int, DdNode*> memo;


      DdNode* root =
          Lsv_BuildCutBdd(
              pObj,
              cut,
              dd,
              memo);


      
      int size =
          Cudd_DagSize(root);



      printf(
          "%d: ",
          nodeId);


      for (size_t j = 0;
           j < cut.leaves.size();
           ++j) {

        if (j)
          printf(" ");

        printf(
            "%d",
            cut.leaves[j]);
      }


      printf(
          ": %d\n",
          size);


      /*
       * 釋放本 cut 所建立的 references。
       */
      for (auto& entry : memo) {

        Cudd_RecursiveDeref(
            dd,
            entry.second);
      }


      Cudd_Quit(dd);
    }
  }
}




static int Lsv_CommandCutBddSize(
    Abc_Frame_t* pAbc,
    int argc,
    char** argv) {

  if (argc != 2) {

    Abc_Print(
        -2,
        "usage: lsv_cut_bddsize <k>\n");

    return 1;
  }


  int k =
      atoi(argv[1]);


  if (k < 2 || k > 6) {

    Abc_Print(
        -1,
        "k must be between 2 and 6.\n");

    return 1;
  }


  Abc_Ntk_t* pNtk =
      Abc_FrameReadNtk(pAbc);


  if (!pNtk) {

    Abc_Print(
        -1,
        "Empty network.\n");

    return 1;
  }


  if (!Abc_NtkIsStrash(pNtk)) {

    Abc_Print(
        -1,
        "Please run strash first.\n");

    return 1;
  }


  Lsv_PrintCutBddSizes(
      pNtk,
      k);


  return 0;
}
// -----------------------------------------------------------------------------
// PA2, Step 1: enumerate the maximum KL cuts.
// This diagnostic command prints the size of each maximum cut.  SAT-based
// flexibility masks (and the final lsv_kl_flex command) are added in Step 2.
// -----------------------------------------------------------------------------

struct LsvKlCut {
  std::vector<int> roots;      // ascending original-network node IDs
  std::vector<int> leaves;     // ascending original-network node IDs
  std::vector<int> interior;   // sorted original-network AND-node IDs

  int size() const {
    return static_cast<int>(roots.size() + interior.size());
  }
};

struct LsvKlKey {
  std::vector<int> roots;
  std::vector<int> leaves;

  bool operator<(const LsvKlKey& other) const {
    if (roots != other.roots)
      return roots < other.roots;
    return leaves < other.leaves;
  }
};

// K2: every root-to-PI path must encounter a leaf.  Constants do not
// terminate at a PI, so they do not violate K2.
static bool Lsv_KlCoversAllPiPaths(
    Abc_Ntk_t* pNtk,
    const std::vector<int>& roots,
    const std::set<int>& leaves,
    std::set<int>* pVisited) {

  std::set<int> visited;
  std::vector<Abc_Obj_t*> stack;
  for (int id : roots)
    stack.push_back(Abc_NtkObj(pNtk, id));

  while (!stack.empty()) {
    Abc_Obj_t* pObj = stack.back();
    stack.pop_back();
    const int id = Abc_ObjId(pObj);

    // A path stops as soon as it encounters a cut leaf.
    if (leaves.count(id))
      continue;
    if (!visited.insert(id).second)
      continue;
    if (Abc_ObjIsPi(pObj))
      return false;
    if (pObj == Abc_AigConst1(pNtk))
      continue;
    if (!Abc_ObjIsNode(pObj))
      return false;  // An unexpected terminal other than PI or constant.

    Abc_Obj_t* pFanin;
    int i;
    Abc_ObjForEachFanin(pObj, pFanin, i)
      stack.push_back(pFanin);
  }

  if (pVisited)
    pVisited->swap(visited);
  return true;
}

// Determine whether a visited node has some downward path to a leaf.  This
// excludes constant-only branches from the formal definition of the interior.
static bool Lsv_KlCanReachLeaf(
    Abc_Ntk_t* pNtk,
    int id,
    const std::set<int>& leaves,
    std::map<int, bool>& memo) {

  if (leaves.count(id))
    return true;
  auto it = memo.find(id);
  if (it != memo.end())
    return it->second;

  Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
  if (pObj == Abc_AigConst1(pNtk) || Abc_ObjIsPi(pObj))
    return memo[id] = false;

  bool found = false;
  Abc_Obj_t* pFanin;
  int i;
  Abc_ObjForEachFanin(pObj, pFanin, i) {
    if (Lsv_KlCanReachLeaf(pNtk, Abc_ObjId(pFanin), leaves, memo))
      found = true;
  }
  return memo[id] = found;
}

// Check K1--K4 exactly; also compute the interior and cut size.
static bool Lsv_ValidateKlCut(
    Abc_Ntk_t* pNtk, int k, int l,
    const std::vector<int>& roots,
    const std::vector<int>& leafIds,
    LsvKlCut& result) {

  if (roots.empty() || static_cast<int>(roots.size()) > l ||
      static_cast<int>(leafIds.size()) > k)
    return false;

  std::set<int> rootSet(roots.begin(), roots.end());
  std::set<int> leafSet(leafIds.begin(), leafIds.end());

  // K1: roots are AND nodes, leaves are PIs or AND nodes, and disjoint.
  for (int root : roots) {
    if (leafSet.count(root) || !Abc_ObjIsNode(Abc_NtkObj(pNtk, root)))
      return false;
  }
  for (int leaf : leafIds) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, leaf);
    if (!Abc_ObjIsPi(pObj) && !Abc_ObjIsNode(pObj))
      return false;
  }

  std::set<int> visited;
  if (!Lsv_KlCoversAllPiPaths(pNtk, roots, leafSet, &visited))
    return false;

  // K3: each leaf must be necessary for K2.  Rechecking K2 with that leaf
  // removed also handles leaves nested below other leaves correctly.
  for (int leaf : leafIds) {
    leafSet.erase(leaf);
    const bool stillCuts = Lsv_KlCoversAllPiPaths(
        pNtk, roots, leafSet, nullptr);
    leafSet.insert(leaf);
    if (stillCuts)
      return false;
  }

  std::map<int, bool> canReachLeaf;
  std::set<int> interiorSet;
  for (int id : visited) {
    if (rootSet.count(id) || leafSet.count(id))
      continue;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsNode(pObj) &&
        Lsv_KlCanReachLeaf(pNtk, id, leafSet, canReachLeaf))
      interiorSet.insert(id);
  }

  // K4: no interior signal may fan out outside the cut or directly to a PO.
  for (int id : interiorSet) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    Abc_Obj_t* pFanout;
    int i;
    Abc_ObjForEachFanout(pObj, pFanout, i) {
      const int fanoutId = Abc_ObjId(pFanout);
      if (!interiorSet.count(fanoutId) && !rootSet.count(fanoutId))
        return false;
    }
  }

  result.roots = roots;
  result.leaves = leafIds;
  result.interior.assign(interiorSet.begin(), interiorSet.end());
  return true;
}

// Incrementally combine single-root k-feasible cuts.  Deduplicate identical
// (root set, leaf set) states before validation or further extension.
static void Lsv_EnumerateKlCutRec(
    Abc_Ntk_t* pNtk, int k, int l,
    const std::vector<int>& allRoots,
    const std::map<int, std::vector<LsvCut> >& singleRootCuts,
    size_t nextRoot,
    const std::vector<int>& roots,
    const LsvCut& leaves,
    std::set<LsvKlKey>& seen,
    int& maxSize,
    std::vector<LsvKlCut>& maxima) {

  if (static_cast<int>(roots.size()) >= l)
    return;

  for (size_t i = nextRoot; i < allRoots.size(); ++i) {
    const int rootId = allRoots[i];
    if (std::binary_search(leaves.leaves.begin(), leaves.leaves.end(), rootId))
      continue;

    auto it = singleRootCuts.find(rootId);
    if (it == singleRootCuts.end())
      continue;

    std::vector<int> newRoots = roots;
    newRoots.push_back(rootId);

    for (const LsvCut& rootCut : it->second) {
      LsvCut merged;
      if (!Lsv_MergeCuts(leaves, rootCut, k, merged))
        continue;
      bool intersectsRoots = false;
      for (int id : newRoots) {
        if (std::binary_search(merged.leaves.begin(), merged.leaves.end(), id)) {
          intersectsRoots = true;
          break;
        }
      }
      if (intersectsRoots)
        continue;

      LsvKlKey key;
      key.roots = newRoots;
      key.leaves = merged.leaves;
      if (!seen.insert(key).second)
        continue;

      LsvKlCut klCut;
      if (Lsv_ValidateKlCut(pNtk, k, l, newRoots, merged.leaves, klCut)) {
        const int size = klCut.size();
        if (size > maxSize) {
          maxSize = size;
          maxima.clear();
        }
        if (size == maxSize)
          maxima.push_back(klCut);
      }

      // K2/K3/K4 can become valid after more roots and leaves are added.
      // Therefore, continue extending even if the current candidate fails.
      Lsv_EnumerateKlCutRec(pNtk, k, l, allRoots, singleRootCuts,
                           i + 1, newRoots, merged, seen, maxSize, maxima);
    }
  }
}

static std::vector<LsvKlCut> Lsv_FindMaximumKlCuts(
    Abc_Ntk_t* pNtk, int k, int l) {

  std::map<int, std::vector<LsvCut> > singleRootCuts;
  Lsv_ComputeCutsForBdd(pNtk, k, singleRootCuts);

  std::vector<int> roots;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i)
    roots.push_back(Abc_ObjId(pObj));
  std::sort(roots.begin(), roots.end());

  std::set<LsvKlKey> seen;
  std::vector<LsvKlCut> maxima;
  std::vector<int> emptyRoots;
  LsvCut emptyLeaves;
  int maxSize = -1;
  Lsv_EnumerateKlCutRec(pNtk, k, l, roots, singleRootCuts,
                       0, emptyRoots, emptyLeaves, seen, maxSize, maxima);
  return maxima;
}

static int Lsv_CommandKlEnum(Abc_Frame_t* pAbc, int argc, char** argv) {
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_enum <k> <l>\n");
    return 1;
  }
  char* endK = nullptr;
  char* endL = nullptr;
  long k = strtol(argv[1], &endK, 10);
  long l = strtol(argv[2], &endL, 10);
  if (*argv[1] == '\0' || *argv[2] == '\0' ||
      *endK != '\0' || *endL != '\0' ||
      k < 2 || k > 6 || l < 1 || l > 4) {
    Abc_Print(-1, "Expected 2 <= k <= 6 and 1 <= l <= 4.\n");
    return 1;
  }

  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Please run strash first.\n");
    return 1;
  }

  const std::vector<LsvKlCut> maxima =
      Lsv_FindMaximumKlCuts(pNtk, static_cast<int>(k), static_cast<int>(l));
  for (const LsvKlCut& cut : maxima) {
    for (size_t i = 0; i < cut.roots.size(); ++i)
      printf("%s%d", i ? " " : "", cut.roots[i]);
    printf(": ");
    for (size_t i = 0; i < cut.leaves.size(); ++i)
      printf("%s%d", i ? " " : "", cut.leaves[i]);
    printf(": size=%d\n", cut.size());
  }
  return 0;
}

class LsvKlMiterBuilder {
 public:
  LsvKlMiterBuilder(Abc_Ntk_t* original, Abc_Ntk_t* miter)
      : pOriginal_(original), pMiter_(miter) {}

  void addPi(int originalId, Abc_Obj_t* miterPi) {
    piCopies_[originalId] = miterPi;
  }

  void addForcedRoot(int originalId, Abc_Obj_t* replacementPi) {
    forcedRoots_[originalId] = replacementPi;
  }

  Abc_Obj_t* copy(Abc_Obj_t* pObj, bool forced) {
    const int id = Abc_ObjId(pObj);
    std::map<int, Abc_Obj_t*>& cache = forced ? forcedCopies_ : originals_;
    std::map<int, Abc_Obj_t*>::const_iterator found = cache.find(id);
    if (found != cache.end())
      return found->second;

    if (forced) {
      std::map<int, Abc_Obj_t*>::const_iterator replaced = forcedRoots_.find(id);
      if (replaced != forcedRoots_.end())
        return cache[id] = replaced->second;
    }

    if (pObj == Abc_AigConst1(pOriginal_))
      return cache[id] = Abc_AigConst1(pMiter_);

    if (Abc_ObjIsPi(pObj)) {
      std::map<int, Abc_Obj_t*>::const_iterator pi = piCopies_.find(id);
      if (pi == piCopies_.end())
        return nullptr;
      return cache[id] = pi->second;
    }

    if (!Abc_ObjIsNode(pObj))
      return nullptr;

    Abc_Obj_t* f0 = copy(Abc_ObjFanin0(pObj), forced);
    Abc_Obj_t* f1 = copy(Abc_ObjFanin1(pObj), forced);
    if (!f0 || !f1)
      return nullptr;
    f0 = Abc_ObjNotCond(f0, Abc_ObjFaninC0(pObj));
    f1 = Abc_ObjNotCond(f1, Abc_ObjFaninC1(pObj));
    return cache[id] = Abc_AigAnd(
        static_cast<Abc_Aig_t*>(pMiter_->pManFunc), f0, f1);
  }

 private:
  Abc_Ntk_t* pOriginal_;
  Abc_Ntk_t* pMiter_;
  std::map<int, Abc_Obj_t*> piCopies_;
  std::map<int, Abc_Obj_t*> forcedRoots_;
  std::map<int, Abc_Obj_t*> originals_;
  std::map<int, Abc_Obj_t*> forcedCopies_;
};

static Abc_Ntk_t* Lsv_BuildKlMiter(
    Abc_Ntk_t* pNtk, const LsvKlCut& cut) {
  Abc_Ntk_t* pMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  if (!pMiter)
    return nullptr;
  pMiter->pName = Extra_UtilStrsav("lsv_kl_flex_miter");

  LsvKlMiterBuilder builder(pNtk, pMiter);
  Abc_Obj_t* pObj;
  int i;
  // Keep all original PIs in exactly their source ordering, followed by
  // the additional root-replacement PIs in ascending root-ID ordering.
  Abc_NtkForEachPi(pNtk, pObj, i)
    builder.addPi(Abc_ObjId(pObj), Abc_NtkCreatePi(pMiter));
  for (int id : cut.roots)
    builder.addForcedRoot(id, Abc_NtkCreatePi(pMiter));

  Abc_Aig_t* pMan = static_cast<Abc_Aig_t*>(pMiter->pManFunc);
  Abc_Obj_t* difference = Abc_ObjNot(Abc_AigConst1(pMiter)); // constant 0
  Abc_NtkForEachPo(pNtk, pObj, i) {
    Abc_Obj_t* driver = Abc_ObjFanin0(pObj);
    Abc_Obj_t* original = builder.copy(driver, false);
    Abc_Obj_t* replaced = builder.copy(driver, true);
    if (!original || !replaced) {
      Abc_NtkDelete(pMiter);
      return nullptr;
    }
    const int inverted = Abc_ObjFaninC0(pObj);
    original = Abc_ObjNotCond(original, inverted);
    replaced = Abc_ObjNotCond(replaced, inverted);
    difference = Abc_AigOr(pMan, difference,
                           Abc_AigXor(pMan, original, replaced));
  }

  // PO index 0 is mu = OR_i(Z_i XOR Z'_i); PO index 1+j is leaf U_j.
  Abc_Obj_t* muOutput = Abc_NtkCreatePo(pMiter);
  Abc_ObjAddFanin(muOutput, difference);
  for (int id : cut.leaves) {
    Abc_Obj_t* leaf = builder.copy(Abc_NtkObj(pNtk, id), false);
    if (!leaf) {
      Abc_NtkDelete(pMiter);
      return nullptr;
    }
    Abc_Obj_t* leafOutput = Abc_NtkCreatePo(pMiter);
    Abc_ObjAddFanin(leafOutput, leaf);
  }
  return pMiter;
}

// Query the same SAT solver under different assumptions; no clauses are
// permanently added between queries.  Return false on infrastructure errors.
static bool Lsv_ComputeKlFlexMasks(
    Abc_Ntk_t* pNtk, const LsvKlCut& cut,
    std::vector<unsigned int>& masks) {
  const int n = static_cast<int>(cut.leaves.size());
  const int m = static_cast<int>(cut.roots.size());
  const int numberOfLeafValues = 1 << n;
  const int numberOfRootValues = 1 << m;
  const unsigned int allRootValuesMask = (1u << numberOfRootValues) - 1u;

  Abc_Ntk_t* pMiter = Lsv_BuildKlMiter(pNtk, cut);
  if (!pMiter)
    return false;

  Aig_Man_t* pAig = Abc_NtkToDar(pMiter, 0, 0);
  if (!pAig) {
    Abc_NtkDelete(pMiter);
    return false;
  }

  // Keep ALL miter outputs unconstrained by the CNF derivation.  In particular
  // mu must not automatically be forced to 1: it is asserted only on the
  // second type of SAT queries, not on the leaf-realizability queries.
  const int numberOfOutputs = Aig_ManCoNum(pAig);
  Cnf_Dat_t* pCnf = Cnf_Derive(pAig, numberOfOutputs);
  if (!pCnf) {
    Aig_ManStop(pAig);
    Abc_NtkDelete(pMiter);
    return false;
  }
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
  if (!pSat) {
    Cnf_DataFree(pCnf);
    Aig_ManStop(pAig);
    Abc_NtkDelete(pMiter);
    return false;
  }

  // Never use original node IDs to locate nodes inside the new miter/AIG.
  // The stable indices are miter PI/PO positions.
  const int muVar = pCnf->pVarNums[Aig_ManCo(pAig, 0)->Id];
  std::vector<int> leafVars(n);
  std::vector<int> rootVars(m);
  for (int i = 0; i < n; ++i)
    leafVars[i] = pCnf->pVarNums[Aig_ManCo(pAig, 1 + i)->Id];
  for (int j = 0; j < m; ++j)
    rootVars[j] = pCnf->pVarNums[
        Aig_ManCi(pAig, Abc_NtkPiNum(pNtk) + j)->Id];

  masks.assign(numberOfLeafValues, 0);
  std::vector<int> assumptions;
  assumptions.reserve(n + m + 1);
  bool ok = true;
  for (int u = 0; u < numberOfLeafValues && ok; ++u) {
    assumptions.clear();
    for (int i = 0; i < n; ++i) {
      // Smallest leaf ID is the MSB of u.
      const int value = (u >> (n - 1 - i)) & 1;
      assumptions.push_back(Abc_Var2Lit(leafVars[i], !value));
    }

    const int realizable = sat_solver_solve(
        pSat, assumptions.data(), assumptions.data() + assumptions.size(),
        0, 0, 0, 0);
    if (realizable == l_Undef) {
      ok = false;
      break;
    }
    if (realizable == l_False) {
      // Satisfiability don't-care: unreachable leaf combinations allow all c.
      masks[u] = allRootValuesMask;
      continue;
    }

    unsigned int mask = 0;
    for (int c = 0; c < numberOfRootValues; ++c) {
      assumptions.resize(n);
      for (int j = 0; j < m; ++j) {
        // Smallest root ID is the MSB of c.
        const int value = (c >> (m - 1 - j)) & 1;
        assumptions.push_back(Abc_Var2Lit(rootVars[j], !value));
      }
      // A counterexample exists exactly when mu == 1.
      assumptions.push_back(Abc_Var2Lit(muVar, 0));
      const int differs = sat_solver_solve(
          pSat, assumptions.data(), assumptions.data() + assumptions.size(),
          0, 0, 0, 0);
      if (differs == l_Undef) {
        ok = false;
        break;
      }
      if (differs == l_False)
        mask |= (1u << c);  // UNSAT => this root value is safe.
    }
    masks[u] = mask;
  }

  sat_solver_delete(pSat);
  Cnf_DataFree(pCnf);
  Aig_ManStop(pAig);
  Abc_NtkDelete(pMiter);
  return ok;
}

static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    return 1;
  }

  char* endK = nullptr;
  char* endL = nullptr;
  const long k = strtol(argv[1], &endK, 10);
  const long l = strtol(argv[2], &endL, 10);
  if (*argv[1] == '\0' || *argv[2] == '\0' ||
      *endK != '\0' || *endL != '\0' ||
      k < 2 || k > 6 || l < 1 || l > 4) {
    Abc_Print(-1, "Expected 2 <= k <= 6 and 1 <= l <= 4.\n");
    return 1;
  }

  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Please run strash first.\n");
    return 1;
  }

  const std::vector<LsvKlCut> maxima =
      Lsv_FindMaximumKlCuts(pNtk, static_cast<int>(k), static_cast<int>(l));

  // Buffer all result lines so that an error never causes partial output.
  std::vector<std::string> lines;
  for (const LsvKlCut& cut : maxima) {
    std::vector<unsigned int> masks;
    if (!Lsv_ComputeKlFlexMasks(pNtk, cut, masks)) {
      Abc_Print(-1, "lsv_kl_flex: failed to compute SAT flexibility.\n");
      return 1;
    }
    std::string line;
    for (size_t i = 0; i < cut.roots.size(); ++i)
      line += std::string(i ? " " : "") + std::to_string(cut.roots[i]);
    line += ": ";
    for (size_t i = 0; i < cut.leaves.size(); ++i)
      line += std::string(i ? " " : "") + std::to_string(cut.leaves[i]);
    line += ":";
    char buffer[16];
    for (unsigned int mask : masks) {
      snprintf(buffer, sizeof(buffer), " %X", mask);
      line += buffer;
    }
    lines.push_back(line);
  }

  for (const std::string& line : lines)
    printf("%s\n", line.c_str());
  return 0;
}
