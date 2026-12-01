#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"

#ifdef ABC_USE_CUDD
#include "bdd/cudd/cudd.h"
#endif

#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <utility>
#include <vector>

ABC_NAMESPACE_IMPL_START

using Lsv_Cut_t = std::vector<int>;
using Lsv_CutList_t = std::vector<Lsv_Cut_t>;
using Lsv_NodeCuts_t = std::map<int, Lsv_CutList_t>;

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTruthTable(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);

static void Lsv_CutSort(Lsv_Cut_t& cut);
static Lsv_Cut_t Lsv_CutMerge(const Lsv_Cut_t& cut0, const Lsv_Cut_t& cut1, int k);
static void Lsv_CutInitPiCuts(Abc_Ntk_t* pNtk, Lsv_NodeCuts_t& nodeCuts);
static bool Lsv_CutContains(const Lsv_CutList_t& cuts, const Lsv_Cut_t& cut);
static void Lsv_CutSortList(Lsv_CutList_t& cuts);
static void Lsv_CutEnumNode(Abc_Obj_t* pNode, int k, const Lsv_NodeCuts_t& nodeCuts,
                            Lsv_CutList_t& cuts);
static void Lsv_CutEnumNtk(Abc_Ntk_t* pNtk, int k, Lsv_NodeCuts_t& nodeCuts);
static int Lsv_TruthTableSimulateRec(Abc_Obj_t* pObj, std::map<int, int>& memo,
                                     const std::map<int, int>& leafVals);
static uint64_t Lsv_TruthTableCompute(Abc_Obj_t* pRoot, const Lsv_Cut_t& cut);
static void Lsv_TruthTablePrintHex(uint64_t tt);
static void Lsv_CutPrintAll(Abc_Ntk_t* pNtk, const Lsv_NodeCuts_t& nodeCuts);
#ifdef ABC_USE_CUDD
static DdNode* Lsv_BddBuildRec(DdManager* dd, Abc_Obj_t* pObj, std::map<int, DdNode*>& memo,
                               const std::map<int, int>& leafVarIdx);
static int Lsv_BddSizeCompute(Abc_Obj_t* pRoot, const Lsv_Cut_t& cut);
#endif
static void Lsv_CutPrintBddSizeAll(Abc_Ntk_t* pNtk, const Lsv_NodeCuts_t& nodeCuts);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTruthTable, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBddSize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void destroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer); }
} lsvPackageRegistrationManager;

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  Abc_Obj_t* pObj;
  int i;

  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }

  Abc_NtkForEachNode(pNtk, pObj, i) {
    printf("Object Id = %d, name = %s\n", Abc_ObjId(pObj), Abc_ObjName(pObj));
  }
  return 0;
}

// Step 4a: merge two cuts into one (union, sort, dedupe, check size <= k).
static void Lsv_CutSort(Lsv_Cut_t& cut) {
  std::sort(cut.begin(), cut.end());
}

static Lsv_Cut_t Lsv_CutMerge(const Lsv_Cut_t& cut0, const Lsv_Cut_t& cut1, int k) {
  Lsv_Cut_t merged = cut0;
  merged.insert(merged.end(), cut1.begin(), cut1.end());
  Lsv_CutSort(merged);
  merged.erase(std::unique(merged.begin(), merged.end()), merged.end());

  if ((int)merged.size() > k) {
    return {};
  }
  return merged;
}

// Step 4b: store trivial cut {pi} for each PI.
static void Lsv_CutInitPiCuts(Abc_Ntk_t* pNtk, Lsv_NodeCuts_t& nodeCuts) {
  Abc_Obj_t* pObj;
  int i;

  Abc_NtkForEachCi(pNtk, pObj, i) {
    if (Abc_ObjFanoutNum(pObj) == 0) {
      continue;
    }
    const int piId = Abc_ObjId(pObj);
    nodeCuts[piId] = Lsv_CutList_t{Lsv_Cut_t{piId}};
  }
}

static bool Lsv_CutContains(const Lsv_CutList_t& cuts, const Lsv_Cut_t& cut) {
  for (const Lsv_Cut_t& existing : cuts) {
    if (existing == cut) {
      return true;
    }
  }
  return false;
}

static void Lsv_CutSortList(Lsv_CutList_t& cuts) {
  for (Lsv_Cut_t& cut : cuts) {
    Lsv_CutSort(cut);
  }
  std::sort(cuts.begin(), cuts.end(),
            [](const Lsv_Cut_t& a, const Lsv_Cut_t& b) { return a < b; });
}

// Step 4c: enumerate cuts for one AND node.
static void Lsv_CutEnumNode(Abc_Obj_t* pNode, int k, const Lsv_NodeCuts_t& nodeCuts,
                            Lsv_CutList_t& cuts) {
  const int nodeId = Abc_ObjId(pNode);

  cuts.push_back(Lsv_Cut_t{nodeId});

  const int fanin0Id = Abc_ObjId(Abc_ObjFanin0(pNode));
  const int fanin1Id = Abc_ObjId(Abc_ObjFanin1(pNode));
  auto it0 = nodeCuts.find(fanin0Id);
  auto it1 = nodeCuts.find(fanin1Id);
  if (it0 == nodeCuts.end() || it1 == nodeCuts.end()) {
    Lsv_CutSortList(cuts);
    return;
  }

  Lsv_CutList_t mergedCuts;
  for (const Lsv_Cut_t& cut0 : it0->second) {
    for (const Lsv_Cut_t& cut1 : it1->second) {
      Lsv_Cut_t merged = Lsv_CutMerge(cut0, cut1, k);
      if (merged.empty()) {
        continue;
      }
      if (!Lsv_CutContains(mergedCuts, merged)) {
        mergedCuts.push_back(std::move(merged));
      }
    }
  }

  for (Lsv_Cut_t& cut : mergedCuts) {
    if (!Lsv_CutContains(cuts, cut)) {
      cuts.push_back(std::move(cut));
    }
  }

  Lsv_CutSortList(cuts);
}

// Step 4d: enumerate cuts for all AND nodes in topological order.
static void Lsv_CutEnumNtk(Abc_Ntk_t* pNtk, int k, Lsv_NodeCuts_t& nodeCuts) {
  Vec_Ptr_t* vNodes = Abc_AigDfs(pNtk, 0, 0);
  Abc_Obj_t* pObj;
  int i;

  Lsv_CutInitPiCuts(pNtk, nodeCuts);

  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    if (!Abc_AigNodeIsAnd(pObj)) {
      continue;
    }
    Lsv_CutList_t cuts;
    Lsv_CutEnumNode(pObj, k, nodeCuts, cuts);
    nodeCuts[Abc_ObjId(pObj)] = std::move(cuts);
  }

  Vec_PtrFree(vNodes);
}

// Step 6: simulate AIG cone for general cuts.
static int Lsv_TruthTableSimulateRec(Abc_Obj_t* pObj, std::map<int, int>& memo,
                                     const std::map<int, int>& leafVals) {
  pObj = Abc_ObjRegular(pObj);
  const int id = Abc_ObjId(pObj);

  auto leafIt = leafVals.find(id);
  if (leafIt != leafVals.end()) {
    return leafIt->second;
  }

  auto memoIt = memo.find(id);
  if (memoIt != memo.end()) {
    return memoIt->second;
  }

  if (Abc_AigNodeIsConst(pObj)) {
    memo[id] = 1;
    return 1;
  }

  if (Abc_AigNodeIsAnd(pObj)) {
    int v0 = Lsv_TruthTableSimulateRec(Abc_ObjFanin0(pObj), memo, leafVals);
    int v1 = Lsv_TruthTableSimulateRec(Abc_ObjFanin1(pObj), memo, leafVals);
    if (Abc_ObjFaninC0(pObj)) {
      v0 = !v0;
    }
    if (Abc_ObjFaninC1(pObj)) {
      v1 = !v1;
    }
    memo[id] = v0 & v1;
    return memo[id];
  }

  memo[id] = 0;
  return 0;
}

static uint64_t Lsv_TruthTableCompute(Abc_Obj_t* pRoot, const Lsv_Cut_t& cut) {
  const int k = (int)cut.size();

  if (k == 1 && cut[0] == (int)Abc_ObjId(pRoot)) {
    return 0x2;
  }

  uint64_t tt = 0;
  for (int i = 0; i < (1 << k); ++i) {
    std::map<int, int> leafVals;
    for (int j = 0; j < k; ++j) {
      leafVals[cut[j]] = (i >> (k - 1 - j)) & 1;
    }

    std::map<int, int> memo;
    if (Lsv_TruthTableSimulateRec(pRoot, memo, leafVals)) {
      tt |= (1ULL << i);
    }
  }
  return tt;
}

static void Lsv_TruthTablePrintHex(uint64_t tt) {
  char buffer[32];
  std::snprintf(buffer, sizeof(buffer), "%llx", (unsigned long long)tt);

  char* p = buffer;
  while (p[0] == '0' && p[1] != '\0') {
    ++p;
  }
  std::printf("%s", p);
}

static void Lsv_CutPrintAll(Abc_Ntk_t* pNtk, const Lsv_NodeCuts_t& nodeCuts) {
  Abc_Obj_t* pObj;
  int i;

  Abc_AigForEachAnd(pNtk, pObj, i) {
    const int nodeId = Abc_ObjId(pObj);
    auto it = nodeCuts.find(nodeId);
    if (it == nodeCuts.end()) {
      continue;
    }

    for (const Lsv_Cut_t& cut : it->second) {
      const uint64_t tt = Lsv_TruthTableCompute(pObj, cut);

      printf("%d:", nodeId);
      for (int leaf : cut) {
        printf(" %d", leaf);
      }
      printf(": ");
      Lsv_TruthTablePrintHex(tt);
      printf("\n");
    }
  }
}

#ifdef ABC_USE_CUDD
// Step 4.2-3: build cut BDD by cone traversal (parallel to truth-table simulation).
static DdNode* Lsv_BddBuildRec(DdManager* dd, Abc_Obj_t* pObj, std::map<int, DdNode*>& memo,
                               const std::map<int, int>& leafVarIdx) {
  pObj = Abc_ObjRegular(pObj);
  const int id = Abc_ObjId(pObj);

  auto leafIt = leafVarIdx.find(id);
  if (leafIt != leafVarIdx.end()) {
    return Cudd_bddIthVar(dd, leafIt->second);
  }

  auto memoIt = memo.find(id);
  if (memoIt != memo.end()) {
    return memoIt->second;
  }

  if (Abc_AigNodeIsConst(pObj)) {
    DdNode* bFunc = dd->one;
    Cudd_Ref(bFunc);
    memo[id] = bFunc;
    return bFunc;
  }

  if (Abc_AigNodeIsAnd(pObj)) {
    DdNode* bFunc0 = Lsv_BddBuildRec(dd, Abc_ObjFanin0(pObj), memo, leafVarIdx);
    DdNode* bFunc1 = Lsv_BddBuildRec(dd, Abc_ObjFanin1(pObj), memo, leafVarIdx);
    Cudd_Ref(bFunc0);
    Cudd_Ref(bFunc1);
    bFunc0 = Cudd_NotCond(bFunc0, Abc_ObjFaninC0(pObj));
    bFunc1 = Cudd_NotCond(bFunc1, Abc_ObjFaninC1(pObj));
    DdNode* bFunc = Cudd_bddAnd(dd, bFunc0, bFunc1);
    Cudd_Ref(bFunc);
    Cudd_RecursiveDeref(dd, bFunc0);
    Cudd_RecursiveDeref(dd, bFunc1);
    memo[id] = bFunc;
    return bFunc;
  }

  DdNode* bFunc = Cudd_ReadLogicZero(dd);
  Cudd_Ref(bFunc);
  memo[id] = bFunc;
  return bFunc;
}

static int Lsv_BddSizeCompute(Abc_Obj_t* pRoot, const Lsv_Cut_t& cut) {
  const int k = (int)cut.size();
  DdManager* dd = Cudd_Init(k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);

  std::map<int, int> leafVarIdx;
  for (int j = 0; j < k; ++j) {
    leafVarIdx[cut[j]] = j;
  }

  std::map<int, DdNode*> memo;
  DdNode* bFunc = Lsv_BddBuildRec(dd, pRoot, memo, leafVarIdx);
  const int size = Cudd_DagSize(bFunc);

  for (const auto& entry : memo) {
    Cudd_RecursiveDeref(dd, entry.second);
  }
  Cudd_Quit(dd);
  return size;
}
#endif

static void Lsv_CutPrintBddSizeAll(Abc_Ntk_t* pNtk, const Lsv_NodeCuts_t& nodeCuts) {
  Abc_Obj_t* pObj;
  int i;

  Abc_AigForEachAnd(pNtk, pObj, i) {
    const int nodeId = Abc_ObjId(pObj);
    auto it = nodeCuts.find(nodeId);
    if (it == nodeCuts.end()) {
      continue;
    }

    for (const Lsv_Cut_t& cut : it->second) {
      printf("%d:", nodeId);
      for (int leaf : cut) {
        printf(" %d", leaf);
      }
      printf(": ");
#ifdef ABC_USE_CUDD
      printf("%d", Lsv_BddSizeCompute(pObj, cut));
#else
      printf("0");
#endif
      printf("\n");
    }
  }
}

static int Lsv_CommandCutTruthTable(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  Lsv_NodeCuts_t nodeCuts;
  int k;

  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only for AIGs (run \"strash\").\n");
    return 1;
  }
  if (argc < 2) {
    Abc_Print(-1, "Missing cut size parameter <k>.\n");
    Abc_Print(-2, "usage: lsv_cut_tt <k>\n");
    return 1;
  }

  k = atoi(argv[1]);
  if (k < 2 || k > 6) {
    Abc_Print(-1, "Invalid cut size k = %d (expected 2 <= k <= 6).\n", k);
    return 1;
  }

  Lsv_CutEnumNtk(pNtk, k, nodeCuts);
  Lsv_CutPrintAll(pNtk, nodeCuts);
  return 0;
}

static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int k;

  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only for AIGs (run \"strash\").\n");
    return 1;
  }
  if (argc < 2) {
    Abc_Print(-1, "Missing cut size parameter <k>.\n");
    Abc_Print(-2, "usage: lsv_cut_bddsize <k>\n");
    return 1;
  }

  k = atoi(argv[1]);
  if (k < 2 || k > 6) {
    Abc_Print(-1, "Invalid cut size k = %d (expected 2 <= k <= 6).\n", k);
    return 1;
  }

  Lsv_NodeCuts_t nodeCuts;
  Lsv_CutEnumNtk(pNtk, k, nodeCuts);
  Lsv_CutPrintBddSizeAll(pNtk, nodeCuts);
  return 0;
}

// ============================================================================
// PA2: lsv_kl_flex <k> <l>
//
// A KL cut (U, V) is described by one (root, cut) pair per root v, where the
// cut C_v is the set of leaves reached from v when the traversal stops at U,
// and the region Reg(v, C_v) is the set of nodes visited from v (excluding the
// leaves).  Every KL cut has exactly one such "canonical" description, and a
// set of pairs is canonical iff no leaf of U lies inside any region.  Then:
//   * the cut region is R = union of regions, its size is |R|,
//   * (K2) holds automatically, the reachability half of (K3) holds because
//     every enumerated cut is reached from its root,
//   * (K3) still needs every leaf to reach a PI avoiding the other leaves,
//   * (K4) needs every non-root node of R to have all fanouts inside R.
// Pairs are sorted by region size, and the search is a branch-and-bound over
// sets of pairs: |R| grows by at most |Reg| per pair added.
// ============================================================================

namespace {

struct Lsv_KlPair_t {
  int root;
  std::vector<int> leaves;  // ascending IDs
  std::vector<int> region;  // nodes reached from root stopping at leaves (incl. root)
};

class Lsv_KlEnum {
 public:
  static const int kMaxK = 8;

  Lsv_KlEnum(Abc_Ntk_t* pNtk, int k, int l) : pNtk_(pNtk), k_(k), l_(l) {
    nObjs_ = Abc_NtkObjNumMax(pNtk);
    regCount_.assign(nObjs_, 0);
    leafCount_.assign(nObjs_, 0);
    rootMark_.assign(nObjs_, 0);
    visStamp_.assign(nObjs_, 0);
    blockStamp_.assign(nObjs_, 0);
    maxRegIdx_.assign(nObjs_, -1);
    leafIndex_.assign(nObjs_, {});
  }

  void Run() {
    BuildOrder();
    BuildPairs();
    BuildIndex();
    best_ = 0;
    cands_.assign(l_ + 1, {});
    // Iterative deepening on the number of roots: each round seeds the bound
    // of the next one with a size that is known to be achievable.
    for (int lim = 1; lim <= l_; ++lim) {
      results_.clear();
      lim_ = lim;
      Search(0, 0);
    }
  }

  const std::vector<int>& Order() const { return order_; }
  const std::set<std::pair<std::vector<int>, std::vector<int>>>& Results() const {
    return results_;
  }

 private:
  struct Cut {
    int n;
    int leaf[kMaxK];
    bool operator<(const Cut& o) const {
      if (n != o.n) return n < o.n;
      return std::lexicographical_compare(leaf, leaf + n, o.leaf, o.leaf + n);
    }
    bool operator==(const Cut& o) const {
      return n == o.n && std::equal(leaf, leaf + n, o.leaf);
    }
  };

  Abc_Ntk_t* pNtk_;
  int k_, l_, lim_ = 0;
  int nObjs_;
  std::vector<int> order_;  // AND nodes in topological order
  std::vector<Lsv_KlPair_t> pairs_;

  // Search indices (pair indices, ascending = region size descending).
  std::vector<std::vector<int>> leafIndex_;  // pairs having a given leaf
  std::vector<std::vector<int>> smallIndex_;  // [t]: pairs with at most t leaves
  std::vector<int> maxRegIdx_;               // largest pair index whose region has the node

  std::vector<int> regCount_, leafCount_;
  std::vector<char> rootMark_;
  std::vector<int> rList_, uList_, vList_;
  std::vector<std::vector<int>> cands_;

  std::vector<int> visStamp_, blockStamp_;
  int visCur_ = 0, blockCur_ = 0;
  std::vector<int> stack_;

  int best_ = 0;
  std::set<std::pair<std::vector<int>, std::vector<int>>> results_;

  Abc_Obj_t* Obj(int id) const { return Abc_NtkObj(pNtk_, id); }

  void BuildOrder() {
    Vec_Ptr_t* vNodes = Abc_AigDfs(pNtk_, 1, 0);
    Abc_Obj_t* pObj;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
      if (Abc_AigNodeIsAnd(pObj)) {
        order_.push_back(Abc_ObjId(pObj));
      }
    }
    Vec_PtrFree(vNodes);
  }

  // Does node u reach a PI along a path that avoids every blocked node
  // (blockStamp_ == blockCur_)?  u itself is not checked against the block.
  bool ReachesPi(int u) {
    Abc_Obj_t* pU = Obj(u);
    if (Abc_ObjIsCi(pU)) return true;
    if (!Abc_AigNodeIsAnd(pU)) return false;
    ++visCur_;
    stack_.clear();
    stack_.push_back(Abc_ObjFaninId1(pU));
    stack_.push_back(Abc_ObjFaninId0(pU));
    while (!stack_.empty()) {
      int id = stack_.back();
      stack_.pop_back();
      if (visStamp_[id] == visCur_) continue;
      visStamp_[id] = visCur_;
      if (blockStamp_[id] == blockCur_) continue;
      Abc_Obj_t* p = Obj(id);
      if (Abc_ObjIsCi(p)) return true;
      if (!Abc_AigNodeIsAnd(p)) continue;
      stack_.push_back(Abc_ObjFaninId1(p));
      stack_.push_back(Abc_ObjFaninId0(p));
    }
    return false;
  }

  // Builds the pair (v, cut) if it can appear in a KL cut: every leaf must be
  // reached from v, and every leaf must reach a PI avoiding the other leaves
  // ((K3) is monotone in U, so a cut failing it is useless for v and for all
  // cuts of the fanouts of v that contain it).
  bool MakePair(int v, const Cut& cut, Lsv_KlPair_t& pair) {
    ++blockCur_;
    for (int j = 0; j < cut.n; ++j) blockStamp_[cut.leaf[j]] = blockCur_;
    for (int j = 0; j < cut.n; ++j) {
      const int u = cut.leaf[j];
      blockStamp_[u] = 0;
      const bool r = ReachesPi(u);
      blockStamp_[u] = blockCur_;
      if (!r) return false;
    }
    ++visCur_;
    pair.root = v;
    pair.leaves.assign(cut.leaf, cut.leaf + cut.n);
    pair.region.clear();
    int nLeavesReached = 0;
    stack_.clear();
    stack_.push_back(v);
    while (!stack_.empty()) {
      int id = stack_.back();
      stack_.pop_back();
      if (visStamp_[id] == visCur_) continue;
      visStamp_[id] = visCur_;
      if (blockStamp_[id] == blockCur_) {
        ++nLeavesReached;
        continue;
      }
      Abc_Obj_t* p = Obj(id);
      if (!Abc_AigNodeIsAnd(p)) {
        if (Abc_ObjIsCi(p)) return false;  // not a cut (cannot happen)
        continue;
      }
      pair.region.push_back(id);
      stack_.push_back(Abc_ObjFaninId0(p));
      stack_.push_back(Abc_ObjFaninId1(p));
    }
    if (nLeavesReached != cut.n) return false;
    std::sort(pair.region.begin(), pair.region.end());
    return true;
  }

  // Enumerates the k-feasible cuts of all nodes and turns every non-trivial
  // cut of an AND node into a (root, cut) pair.
  void BuildPairs() {
    std::vector<std::vector<Cut>> cuts(nObjs_);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i) {
      Cut c;
      c.n = 1;
      c.leaf[0] = Abc_ObjId(pObj);
      cuts[Abc_ObjId(pObj)].push_back(c);
    }
    {
      Cut c;
      c.n = 0;
      cuts[Abc_ObjId(Abc_AigConst1(pNtk_))].push_back(c);
    }

    std::vector<Cut> list;
    Lsv_KlPair_t pair;
    for (int v : order_) {
      Abc_Obj_t* pNode = Obj(v);
      const auto& c0s = cuts[Abc_ObjFaninId0(pNode)];
      const auto& c1s = cuts[Abc_ObjFaninId1(pNode)];
      list.clear();
      for (const Cut& c0 : c0s) {
        for (const Cut& c1 : c1s) {
          Cut m;
          m.n = 0;
          int a = 0, b = 0;
          bool ok = true;
          while (a < c0.n || b < c1.n) {
            int x;
            if (b == c1.n || (a < c0.n && c0.leaf[a] < c1.leaf[b])) {
              x = c0.leaf[a++];
            } else if (a == c0.n || c1.leaf[b] < c0.leaf[a]) {
              x = c1.leaf[b++];
            } else {
              x = c0.leaf[a++];
              ++b;
            }
            if (m.n == k_) {
              ok = false;
              break;
            }
            m.leaf[m.n++] = x;
          }
          if (ok) list.push_back(m);
        }
      }
      std::sort(list.begin(), list.end());
      list.erase(std::unique(list.begin(), list.end()), list.end());

      std::vector<Cut>& mine = cuts[v];
      Cut triv;
      triv.n = 1;
      triv.leaf[0] = v;
      mine.push_back(triv);
      for (const Cut& c : list) {
        if (!MakePair(v, c, pair)) continue;
        mine.push_back(c);
        pairs_.push_back(pair);
      }
      // Cuts of v are no longer needed once all fanouts are processed, but
      // they are small enough to keep.
    }
    std::stable_sort(pairs_.begin(), pairs_.end(),
                     [](const Lsv_KlPair_t& a, const Lsv_KlPair_t& b) {
                       return a.region.size() > b.region.size();
                     });
  }

  void BuildIndex() {
    smallIndex_.assign(k_ + 1, {});
    for (int q = 0; q < (int)pairs_.size(); ++q) {
      const Lsv_KlPair_t& p = pairs_[q];
      for (int u : p.leaves) leafIndex_[u].push_back(q);
      for (int w : p.region) maxRegIdx_[w] = q;
      for (int t = (int)p.leaves.size(); t <= k_; ++t) smallIndex_[t].push_back(q);
    }
  }

  bool TryAdd(const Lsv_KlPair_t& p) {
    if (rootMark_[p.root]) return false;
    int nNew = 0;
    for (int u : p.leaves) {
      if (regCount_[u]) return false;  // leaf inside the region: not canonical
      if (!leafCount_[u]) ++nNew;
    }
    if ((int)uList_.size() + nNew > k_) return false;
    for (int w : p.region) {
      if (leafCount_[w]) return false;  // a leaf inside the new region
    }
    for (int u : p.leaves) {
      if (leafCount_[u]++ == 0) uList_.push_back(u);
    }
    for (int w : p.region) {
      if (regCount_[w]++ == 0) rList_.push_back(w);
    }
    rootMark_[p.root] = 1;
    vList_.push_back(p.root);
    return true;
  }

  void Remove(const Lsv_KlPair_t& p, size_t rSize, size_t uSize) {
    for (int u : p.leaves) --leafCount_[u];
    for (int w : p.region) --regCount_[w];
    rootMark_[p.root] = 0;
    vList_.pop_back();
    rList_.resize(rSize);
    uList_.resize(uSize);
  }

  // Checks (K4) for the current state.  Returns 1 if it holds, 0 if it is
  // violated but may still be repaired by pairs with index >= next, and -1 if
  // no extension can repair it.  A violation at interior node w can only be
  // repaired by a later pair whose region contains w (w becomes a root, or a
  // fanout of w enters the cut, whose region then contains w as well).
  int CheckK4(int next, bool canExtend) {
    int res = 1;
    for (int w : rList_) {
      if (rootMark_[w]) continue;
      Abc_Obj_t* pW = Obj(w);
      Abc_Obj_t* pF;
      int i;
      Abc_ObjForEachFanout(pW, pF, i) {
        if (!Abc_AigNodeIsAnd(pF) || !regCount_[Abc_ObjId(pF)]) {
          if (!canExtend || maxRegIdx_[w] < next) return -1;
          res = 0;
          break;
        }
      }
    }
    return res;
  }

  void Record() {
    const int size = (int)rList_.size();
    // (K3): every leaf reaches a PI avoiding the other leaves.
    ++blockCur_;
    for (int u : uList_) blockStamp_[u] = blockCur_;
    for (int u : uList_) {
      if (!ReachesPi(u)) return;
    }
    if (size > best_) {
      best_ = size;
      results_.clear();
    }
    std::vector<int> roots = vList_, leaves = uList_;
    std::sort(roots.begin(), roots.end());
    std::sort(leaves.begin(), leaves.end());
    results_.emplace(std::move(roots), std::move(leaves));
  }

  void Search(int start, int depth) {
    if (depth == lim_) return;
    const long r = lim_ - depth;
    std::vector<int>& cands = cands_[depth];
    cands.clear();
    if (depth == 0) {
      for (int q = 0; q < (int)pairs_.size(); ++q) {
        if (r * (long)pairs_[q].region.size() < best_) break;
        cands.push_back(q);
      }
    } else {
      // A new pair either shares a leaf with U, or is disjoint from U and
      // small enough to fit in the remaining leaf budget.
      const long need = best_ - (long)rList_.size();
      auto collect = [&](const std::vector<int>& lst) {
        auto it = std::lower_bound(lst.begin(), lst.end(), start);
        for (; it != lst.end(); ++it) {
          if (r * (long)pairs_[*it].region.size() < need) break;
          cands.push_back(*it);
        }
      };
      for (int u : uList_) collect(leafIndex_[u]);
      const int room = k_ - (int)uList_.size();
      if (room >= 1) collect(smallIndex_[room]);
      std::sort(cands.begin(), cands.end());
      cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
    }
    for (size_t j = 0; j < cands.size(); ++j) {
      const int q = cands[j];
      const Lsv_KlPair_t& p = pairs_[q];
      if ((long)rList_.size() + r * (long)p.region.size() < best_) break;
      const size_t rSize = rList_.size(), uSize = uList_.size();
      if (!TryAdd(p)) continue;
      const bool canExtend = depth + 1 < lim_;
      const int k4 = CheckK4(q + 1, canExtend);
      if (k4 == 1 && (int)rList_.size() >= best_) Record();
      if (k4 >= 0 && canExtend) Search(q + 1, depth + 1);
      Remove(p, rSize, uSize);
    }
  }
};

// Flexibility of one KL cut via a SAT miter (copy C' only duplicates TFO(V)).
static void Lsv_KlComputeFlex(Abc_Ntk_t* pNtk, const std::vector<int>& order,
                              const std::vector<int>& roots, const std::vector<int>& leaves,
                              std::vector<unsigned>& masks) {
  const int nObjs = Abc_NtkObjNumMax(pNtk);
  const int n = (int)leaves.size();
  const int m = (int)roots.size();
  const unsigned full = (m >= 5) ? 0xFFFFFFFFu : ((1u << (1u << m)) - 1u);
  masks.assign(1u << n, full);

  // Transitive fanout of the roots.
  std::vector<char> inTfo(nObjs, 0), isRoot(nObjs, 0);
  for (int v : roots) inTfo[v] = isRoot[v] = 1;
  for (int id : order) {
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    if (inTfo[Abc_ObjFaninId0(p)] || inTfo[Abc_ObjFaninId1(p)]) inTfo[id] = 1;
  }

  // POs whose function may change.
  std::vector<Abc_Obj_t*> affected;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPo(pNtk, pObj, i) {
    if (inTfo[Abc_ObjFaninId0(pObj)]) affected.push_back(pObj);
  }
  if (affected.empty()) return;  // forcing the roots is never observable

  // Nodes needed in copy C: TFI of the affected PO drivers and of the leaves.
  std::vector<char> need(nObjs, 0);
  std::vector<int> stack;
  for (Abc_Obj_t* pPo : affected) stack.push_back(Abc_ObjFaninId0(pPo));
  for (int u : leaves) stack.push_back(u);
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (need[id]) continue;
    need[id] = 1;
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    if (Abc_AigNodeIsAnd(p)) {
      stack.push_back(Abc_ObjFaninId0(p));
      stack.push_back(Abc_ObjFaninId1(p));
    }
  }

  // Variable assignment.
  int nVars = 0;
  std::vector<int> varC(nObjs, -1), varP(nObjs, -1);
  for (int id = 0; id < nObjs; ++id) {
    if (need[id]) varC[id] = nVars++;
  }
  std::vector<int> pVars(m);
  for (int j = 0; j < m; ++j) {
    pVars[j] = nVars++;
    varP[roots[j]] = pVars[j];
  }
  for (int id : order) {
    if (inTfo[id] && need[id] && !isRoot[id]) varP[id] = nVars++;
  }
  std::vector<int> xorVars;
  for (size_t j = 0; j < affected.size(); ++j) xorVars.push_back(nVars++);
  const int muVar = nVars++;

  auto varOfP = [&](int id) { return inTfo[id] ? varP[id] : varC[id]; };

  sat_solver* pSat = sat_solver_new();
  sat_solver_setnvars(pSat, nVars);
  const int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  if (need[constId]) sat_solver_add_const(pSat, varC[constId], 0);
  for (int id : order) {
    if (!need[id]) continue;
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    const int f0 = Abc_ObjFaninId0(p), f1 = Abc_ObjFaninId1(p);
    sat_solver_add_and(pSat, varC[id], varC[f0], varC[f1], Abc_ObjFaninC0(p),
                       Abc_ObjFaninC1(p), 0);
    if (inTfo[id] && !isRoot[id]) {
      sat_solver_add_and(pSat, varP[id], varOfP(f0), varOfP(f1), Abc_ObjFaninC0(p),
                         Abc_ObjFaninC1(p), 0);
    }
  }
  std::vector<lit> clause;
  clause.push_back(toLitCond(muVar, 1));
  for (size_t j = 0; j < affected.size(); ++j) {
    const int drv = Abc_ObjFaninId0(affected[j]);
    sat_solver_add_xor(pSat, xorVars[j], varC[drv], varOfP(drv), 0);
    clause.push_back(toLitCond(xorVars[j], 0));
  }
  sat_solver_addclause(pSat, clause.data(), clause.data() + clause.size());

  std::vector<lit> assume(n + m + 1);
  for (unsigned uVal = 0; uVal < (1u << n); ++uVal) {
    for (int j = 0; j < n; ++j) {
      const int bit = (uVal >> (n - 1 - j)) & 1;
      assume[j] = toLitCond(varC[leaves[j]], !bit);
    }
    int status = sat_solver_solve(pSat, assume.data(), assume.data() + n, 0, 0, 0, 0);
    if (status != l_True) continue;  // u never produced: everything allowed
    unsigned mask = 0;
    for (unsigned cVal = 0; cVal < (1u << m); ++cVal) {
      for (int j = 0; j < m; ++j) {
        const int bit = (cVal >> (m - 1 - j)) & 1;
        assume[n + j] = toLitCond(pVars[j], !bit);
      }
      assume[n + m] = toLitCond(muVar, 0);
      status = sat_solver_solve(pSat, assume.data(), assume.data() + n + m + 1, 0, 0, 0, 0);
      if (status == l_False) mask |= (1u << cVal);
    }
    masks[uVal] = mask;
  }
  sat_solver_delete(pSat);
}

}  // namespace

static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only for AIGs (run \"strash\").\n");
    return 1;
  }
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    return 1;
  }
  const int k = atoi(argv[1]);
  const int l = atoi(argv[2]);
  if (k < 1 || l < 1 || l > 4 || k > Lsv_KlEnum::kMaxK) {
    Abc_Print(-1, "Invalid parameters k = %d, l = %d.\n", k, l);
    return 1;
  }

  Lsv_KlEnum klEnum(pNtk, k, l);
  klEnum.Run();

  std::vector<unsigned> masks;
  for (const auto& cut : klEnum.Results()) {
    const std::vector<int>& roots = cut.first;
    const std::vector<int>& leaves = cut.second;
    Lsv_KlComputeFlex(pNtk, klEnum.Order(), roots, leaves, masks);
    for (size_t j = 0; j < roots.size(); ++j) printf(j ? " %d" : "%d", roots[j]);
    printf(":");
    for (int u : leaves) printf(" %d", u);
    printf(":");
    for (unsigned mask : masks) printf(" %X", mask);
    printf("\n");
  }
  fflush(stdout);
  return 0;
}

ABC_NAMESPACE_IMPL_END
