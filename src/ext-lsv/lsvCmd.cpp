#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/bsat/satSolver.h"
#include "proof/fraig/fraig.h"

#include <algorithm>
#include <cstring>
#include <vector>

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTT(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTT, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBddSize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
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

typedef std::vector<int> Lsv_Cut_t;

// returns true if a is a subset of b (both sorted)
static bool Lsv_CutIsSubset(const Lsv_Cut_t& a, const Lsv_Cut_t& b) {
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) {
      i++;
      j++;
    } else if (a[i] > b[j]) {
      j++;
    } else {
      return false;
    }
  }
  return i == a.size();
}

// adds a cut unless it is dominated; removes existing cuts it dominates
static void Lsv_CutSetAdd(std::vector<Lsv_Cut_t>& cuts, const Lsv_Cut_t& cut) {
  for (size_t i = 0; i < cuts.size(); i++) {
    if (Lsv_CutIsSubset(cuts[i], cut)) return;
  }
  size_t n = 0;
  for (size_t i = 0; i < cuts.size(); i++) {
    if (!Lsv_CutIsSubset(cut, cuts[i])) cuts[n++] = cuts[i];
  }
  cuts.resize(n);
  cuts.push_back(cut);
}

// enumerates all irredundant k-feasible cuts of every object, indexed by ID
static void Lsv_NtkEnumerateCuts(Abc_Ntk_t* pNtk, int k,
                                 std::vector<std::vector<Lsv_Cut_t> >& cuts) {
  Abc_Obj_t* pObj;
  int i;
  cuts.assign(Abc_NtkObjNumMax(pNtk), std::vector<Lsv_Cut_t>());
  Abc_NtkForEachPi(pNtk, pObj, i) {
    cuts[Abc_ObjId(pObj)].push_back(Lsv_Cut_t(1, Abc_ObjId(pObj)));
  }
  // nodes of a strashed AIG are stored in topological order
  Abc_NtkForEachNode(pNtk, pObj, i) {
    std::vector<Lsv_Cut_t>& res = cuts[Abc_ObjId(pObj)];
    const std::vector<Lsv_Cut_t>& cuts0 = cuts[Abc_ObjFaninId0(pObj)];
    const std::vector<Lsv_Cut_t>& cuts1 = cuts[Abc_ObjFaninId1(pObj)];
    res.push_back(Lsv_Cut_t(1, Abc_ObjId(pObj)));
    for (size_t a = 0; a < cuts0.size(); a++) {
      for (size_t b = 0; b < cuts1.size(); b++) {
        Lsv_Cut_t merged;
        std::set_union(cuts0[a].begin(), cuts0[a].end(), cuts1[b].begin(),
                       cuts1[b].end(), std::back_inserter(merged));
        if ((int)merged.size() <= k) Lsv_CutSetAdd(res, merged);
      }
    }
  }
}

// simulates the cone of pObj; leaves are marked with the current trav ID
static word Lsv_NodeSimulate(Abc_Obj_t* pObj, std::vector<word>& sims) {
  if (Abc_NodeIsTravIdCurrent(pObj)) return sims[Abc_ObjId(pObj)];
  Abc_NodeSetTravIdCurrent(pObj);
  word res;
  if (Abc_AigNodeIsConst(pObj)) {
    res = ~(word)0;
  } else {
    assert(Abc_ObjIsNode(pObj));
    word s0 = Lsv_NodeSimulate(Abc_ObjFanin0(pObj), sims);
    word s1 = Lsv_NodeSimulate(Abc_ObjFanin1(pObj), sims);
    if (Abc_ObjFaninC0(pObj)) s0 = ~s0;
    if (Abc_ObjFaninC1(pObj)) s1 = ~s1;
    res = s0 & s1;
  }
  return sims[Abc_ObjId(pObj)] = res;
}

// computes the truth table of pRoot in terms of the cut leaves; the first
// leaf is the most significant bit of the input assignment
static word Lsv_CutTruthTable(Abc_Obj_t* pRoot, const Lsv_Cut_t& cut,
                              std::vector<word>& sims) {
  static const word s_Vars[6] = {
      ABC_CONST(0xAAAAAAAAAAAAAAAA), ABC_CONST(0xCCCCCCCCCCCCCCCC),
      ABC_CONST(0xF0F0F0F0F0F0F0F0), ABC_CONST(0xFF00FF00FF00FF00),
      ABC_CONST(0xFFFF0000FFFF0000), ABC_CONST(0xFFFFFFFF00000000)};
  Abc_Ntk_t* pNtk = Abc_ObjNtk(pRoot);
  int n = (int)cut.size();
  assert(n <= 6);
  Abc_NtkIncrementTravId(pNtk);
  for (int j = 0; j < n; j++) {
    Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, cut[j]);
    Abc_NodeSetTravIdCurrent(pLeaf);
    sims[cut[j]] = s_Vars[n - 1 - j];
  }
  word tt = Lsv_NodeSimulate(pRoot, sims);
  if (n < 6) tt &= (((word)1) << (1 << n)) - 1;
  return tt;
}

void Lsv_NtkCutTT(Abc_Ntk_t* pNtk, int k) {
  std::vector<std::vector<Lsv_Cut_t> > cuts;
  std::vector<word> sims(Abc_NtkObjNumMax(pNtk), 0);
  Abc_Obj_t* pObj;
  int i;
  Lsv_NtkEnumerateCuts(pNtk, k, cuts);
  Abc_NtkForEachNode(pNtk, pObj, i) {
    const std::vector<Lsv_Cut_t>& nodeCuts = cuts[Abc_ObjId(pObj)];
    for (size_t c = 0; c < nodeCuts.size(); c++) {
      printf("%d:", Abc_ObjId(pObj));
      for (size_t j = 0; j < nodeCuts[c].size(); j++) {
        printf(" %d", nodeCuts[c][j]);
      }
      printf(": %llX\n",
             (unsigned long long)Lsv_CutTruthTable(pObj, nodeCuts[c], sims));
    }
  }
}

// builds the BDD of the cone of pObj; leaves are marked with the current trav
// ID; every node built is referenced and recorded in vVisited
static DdNode* Lsv_NodeBuildBdd(DdManager* dd, Abc_Obj_t* pObj,
                                std::vector<DdNode*>& bdds,
                                std::vector<int>& vVisited) {
  if (Abc_NodeIsTravIdCurrent(pObj)) return bdds[Abc_ObjId(pObj)];
  Abc_NodeSetTravIdCurrent(pObj);
  DdNode* res;
  if (Abc_AigNodeIsConst(pObj)) {
    res = Cudd_ReadOne(dd);
  } else {
    assert(Abc_ObjIsNode(pObj));
    DdNode* bdd0 = Lsv_NodeBuildBdd(dd, Abc_ObjFanin0(pObj), bdds, vVisited);
    DdNode* bdd1 = Lsv_NodeBuildBdd(dd, Abc_ObjFanin1(pObj), bdds, vVisited);
    res = Cudd_bddAnd(dd, Cudd_NotCond(bdd0, Abc_ObjFaninC0(pObj)),
                      Cudd_NotCond(bdd1, Abc_ObjFaninC1(pObj)));
  }
  Cudd_Ref(res);
  vVisited.push_back(Abc_ObjId(pObj));
  return bdds[Abc_ObjId(pObj)] = res;
}

// computes the ROBDD size of pRoot in terms of the cut leaves; leaf j becomes
// BDD variable j, so leaves with smaller IDs are closer to the root
static int Lsv_CutBddSize(DdManager* dd, Abc_Obj_t* pRoot, const Lsv_Cut_t& cut,
                          std::vector<DdNode*>& bdds) {
  Abc_Ntk_t* pNtk = Abc_ObjNtk(pRoot);
  std::vector<int> vVisited;
  Abc_NtkIncrementTravId(pNtk);
  for (size_t j = 0; j < cut.size(); j++) {
    Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, cut[j]);
    Abc_NodeSetTravIdCurrent(pLeaf);
    bdds[cut[j]] = Cudd_bddIthVar(dd, (int)j);
    Cudd_Ref(bdds[cut[j]]);
    vVisited.push_back(cut[j]);
  }
  int size = Cudd_DagSize(Lsv_NodeBuildBdd(dd, pRoot, bdds, vVisited));
  for (size_t j = 0; j < vVisited.size(); j++) {
    Cudd_RecursiveDeref(dd, bdds[vVisited[j]]);
  }
  return size;
}

void Lsv_NtkCutBddSize(Abc_Ntk_t* pNtk, int k) {
  std::vector<std::vector<Lsv_Cut_t> > cuts;
  std::vector<DdNode*> bdds(Abc_NtkObjNumMax(pNtk), NULL);
  DdManager* dd = Cudd_Init(0, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
  Abc_Obj_t* pObj;
  int i;
  Lsv_NtkEnumerateCuts(pNtk, k, cuts);
  Abc_NtkForEachNode(pNtk, pObj, i) {
    const std::vector<Lsv_Cut_t>& nodeCuts = cuts[Abc_ObjId(pObj)];
    for (size_t c = 0; c < nodeCuts.size(); c++) {
      printf("%d:", Abc_ObjId(pObj));
      for (size_t j = 0; j < nodeCuts[c].size(); j++) {
        printf(" %d", nodeCuts[c][j]);
      }
      printf(": %d\n", Lsv_CutBddSize(dd, pObj, nodeCuts[c], bdds));
    }
  }
  Cudd_Quit(dd);
}

int Lsv_CommandCutTT(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  int k;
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (argc != globalUtilOptind + 1) {
    Abc_Print(-1, "Please specify the cut size.\n");
    return 1;
  }
  k = atoi(argv[globalUtilOptind]);
  if (k < 1 || k > 6) {
    Abc_Print(-1, "Cut size must be between 1 and 6.\n");
    return 1;
  }
  Lsv_NtkCutTT(pNtk, k);
  return 0;

usage:
  Abc_Print( -2, "usage: lsv_cut_tt <k>\n" );
  Abc_Print( -2, "\t        enumerate all k-feasible cuts of every internal AIG node\n" );
  Abc_Print( -2, "\t        and print their truth tables\n" );
  Abc_Print( -2, "\t-h    : print the command usage\n" );
  return 1;
}

int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  int k;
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (argc != globalUtilOptind + 1) {
    Abc_Print(-1, "Please specify the cut size.\n");
    return 1;
  }
  k = atoi(argv[globalUtilOptind]);
  if (k < 1) {
    Abc_Print(-1, "Cut size must be at least 1.\n");
    return 1;
  }
  Lsv_NtkCutBddSize(pNtk, k);
  return 0;

usage:
  Abc_Print( -2, "usage: lsv_cut_bddsize <k>\n" );
  Abc_Print( -2, "\t        enumerate all k-feasible cuts of every internal AIG node\n" );
  Abc_Print( -2, "\t        and print the sizes of their ROBDDs\n" );
  Abc_Print( -2, "\t-h    : print the command usage\n" );
  return 1;
}

// ======================================================================
// PA2: KL cut enumeration and flexibility computation
// ======================================================================

struct Lsv_KlCut_t {
  std::vector<int> V;  // roots, ascending ID
  std::vector<int> U;  // leaves, ascending ID
  int size;
};

#define LSV_KL_SIMW 32  // 64-bit words of random patterns per node

// random simulation of the whole AIG, shared by all cuts
static void Lsv_KlSimulate(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order,
                           std::vector<word>& sim) {
  const int W = LSV_KL_SIMW;
  Abc_Obj_t* pObj;
  int i;
  sim.assign((size_t)Abc_NtkObjNumMax(pNtk) * W, 0);
  word* s = &sim[(size_t)Abc_ObjId(Abc_AigConst1(pNtk)) * W];
  for (int w = 0; w < W; w++) s[w] = ~(word)0;
  word x = 0x9E3779B97F4A7C15ULL;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    s = &sim[(size_t)Abc_ObjId(pObj) * W];
    for (int w = 0; w < W; w++) {
      x ^= x << 13, x ^= x >> 7, x ^= x << 17;
      s[w] = x;
    }
  }
  for (size_t j = 0; j < order.size(); j++) {
    pObj = order[j];
    s = &sim[(size_t)Abc_ObjId(pObj) * W];
    const word* a = &sim[(size_t)Abc_ObjFaninId0(pObj) * W];
    const word* b = &sim[(size_t)Abc_ObjFaninId1(pObj) * W];
    word ca = Abc_ObjFaninC0(pObj) ? ~(word)0 : 0;
    word cb = Abc_ObjFaninC1(pObj) ? ~(word)0 : 0;
    for (int w = 0; w < W; w++) s[w] = (a[w] ^ ca) & (b[w] ^ cb);
  }
}

// Decides one hard query with ABC's prover (rewriting + fraiging), which is
// much stronger than plain CNF on deep arithmetic. The query AIG asserts the
// leaves equal u and some observing PO differs when the roots in D flip.
// Returns 1 (SAT), 0 (UNSAT) or -1 (undecided).
static int Lsv_KlIvyQuery(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order,
                          const std::vector<char>& inCone, const Lsv_KlCut_t& cut,
                          int u, int D, const std::vector<int>& tfo,
                          const std::vector<int>& pos) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  Abc_Obj_t* pObj;
  int i;
  Abc_Ntk_t* pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
  std::vector<Abc_Obj_t*> mC(nObjs, (Abc_Obj_t*)NULL), mD(nObjs, (Abc_Obj_t*)NULL);
  mC[Abc_ObjId(Abc_AigConst1(pNtk))] = Abc_AigConst1(pNew);
  Abc_NtkForEachCi(pNtk, pObj, i) {
    Abc_Obj_t* pPi = Abc_NtkCreatePi(pNew);
    Abc_ObjAssignName(pPi, Abc_ObjName(pObj), NULL);
    mC[Abc_ObjId(pObj)] = pPi;
  }
  for (size_t j = 0; j < order.size(); j++) {
    pObj = order[j];
    if (!inCone[Abc_ObjId(pObj)]) continue;
    mC[Abc_ObjId(pObj)] = Abc_AigAnd(
        pMan, Abc_ObjNotCond(mC[Abc_ObjFaninId0(pObj)], Abc_ObjFaninC0(pObj)),
        Abc_ObjNotCond(mC[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC1(pObj)));
  }
  for (int j = 0; j < m; j++)
    if (((D >> (m - 1 - j)) & 1) && inCone[cut.V[j]])
      mD[cut.V[j]] = Abc_ObjNot(mC[cut.V[j]]);
  for (size_t t = 0; t < tfo.size(); t++) {
    int id = tfo[t];
    if (!inCone[id]) continue;
    pObj = Abc_NtkObj(pNtk, id);
    int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
    mD[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(mD[f0] ? mD[f0] : mC[f0], Abc_ObjFaninC0(pObj)),
                        Abc_ObjNotCond(mD[f1] ? mD[f1] : mC[f1], Abc_ObjFaninC1(pObj)));
  }
  Abc_Obj_t* pDiff = Abc_ObjNot(Abc_AigConst1(pNew));
  for (size_t t = 0; t < pos.size(); t++)
    pDiff = Abc_AigOr(pMan, pDiff, Abc_AigXor(pMan, mC[pos[t]], mD[pos[t]]));
  Abc_Obj_t* pOut = pDiff;
  for (int j = 0; j < n; j++)
    pOut = Abc_AigAnd(pMan, pOut,
                      Abc_ObjNotCond(mC[cut.U[j]], !((u >> (n - 1 - j)) & 1)));
  Abc_Obj_t* pPo = Abc_NtkCreatePo(pNew);
  Abc_ObjAddFanin(pPo, pOut);
  Abc_ObjAssignName(pPo, (char*)"lsv_query", NULL);
  Abc_AigCleanup(pMan);
  Prove_Params_t Params;
  Prove_ParamsSetDefault(&Params);
  int r = Abc_NtkIvyProve(&pNew, &Params);
  Abc_NtkDelete(pNew);
  return r == 1 ? 0 : r == 0 ? 1 : -1;
}

// Computes the mask of A(u) for every leaf value u. For a reachable u the
// roots take fixed values c0(u), so c is allowed iff flipping the roots in
// D = c ^ c0(u) is unobservable at every PO whenever the leaves equal u.
// Random simulation finds most witnesses (c not allowed, u reachable); SAT
// is only used for the remaining proofs. The miter for D copies just the
// fanout of the flipped roots; unflipped roots share the original variables.
static void Lsv_KlCutFlex(Abc_Ntk_t* pNtk,
                          const std::vector<Abc_Obj_t*>& order,
                          const std::vector<word>& sim,
                          const Lsv_KlCut_t& cut,
                          std::vector<unsigned>& masks) {
  const int W = LSV_KL_SIMW;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  int nU = 1 << n, nC = 1 << m;
  unsigned full = (nC == 32) ? ~0u : (1u << nC) - 1;
  Abc_Obj_t* pObj;
  int i;
  std::vector<int> rootIdx(nObjs, -1);
  for (int j = 0; j < m; j++) rootIdx[cut.V[j]] = j;  // root j is bit m-1-j of c

  // c0(u) by local simulation of the nodes inside the cut
  std::vector<char> isLeaf(nObjs, 0), inCut(nObjs, 0);
  std::vector<int> stack;
  for (int j = 0; j < n; j++) isLeaf[cut.U[j]] = 1;
  for (int j = 0; j < m; j++) stack.push_back(cut.V[j]);
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (inCut[id] || isLeaf[id]) continue;
    inCut[id] = 1;
    stack.push_back(Abc_ObjFaninId0(Abc_NtkObj(pNtk, id)));
    stack.push_back(Abc_ObjFaninId1(Abc_NtkObj(pNtk, id)));
  }
  std::vector<Abc_Obj_t*> vInside;
  for (size_t j = 0; j < order.size(); j++)
    if (inCut[Abc_ObjId(order[j])]) vInside.push_back(order[j]);
  std::vector<char> val(nObjs, 0);
  std::vector<unsigned> c0(nU, 0);
  for (int u = 0; u < nU; u++) {
    for (int j = 0; j < n; j++) val[cut.U[j]] = (u >> (n - 1 - j)) & 1;
    for (size_t j = 0; j < vInside.size(); j++) {
      Abc_Obj_t* pNode = vInside[j];
      val[Abc_ObjId(pNode)] =
          (val[Abc_ObjFaninId0(pNode)] ^ Abc_ObjFaninC0(pNode)) &
          (val[Abc_ObjFaninId1(pNode)] ^ Abc_ObjFaninC1(pNode));
    }
    for (int j = 0; j < m; j++) c0[u] = (c0[u] << 1) | val[cut.V[j]];
  }

  // patterns where the leaves equal u
  std::vector<word> pat((size_t)nU * W);
  std::vector<char> seen(nU, 0);
  for (int u = 0; u < nU; u++) {
    for (int w = 0; w < W; w++) {
      word x = ~(word)0;
      for (int j = 0; j < n; j++) {
        word s = sim[(size_t)cut.U[j] * W + w];
        x &= ((u >> (n - 1 - j)) & 1) ? s : ~s;
      }
      pat[(size_t)u * W + w] = x;
      if (x) seen[u] = 1;
    }
  }

  // for every flip set D: its fanout (unflipped roots block it), observing
  // POs, and simulated witnesses
  std::vector<int> stamp(nObjs, 0);
  std::vector<word> simD((size_t)nObjs * W);
  std::vector<std::vector<int> > tfoD(nC), poD(nC);
  std::vector<unsigned> bad(nU, 0);  // c proven not allowed for u
  std::vector<word> diff(W);
  for (int D = 1; D < nC; D++) {
    for (int j = 0; j < m; j++) {
      if (!((D >> (m - 1 - j)) & 1)) continue;
      int id = cut.V[j];
      stamp[id] = D;
      for (int w = 0; w < W; w++)
        simD[(size_t)id * W + w] = ~sim[(size_t)id * W + w];
    }
    for (size_t j = 0; j < order.size(); j++) {
      pObj = order[j];
      int id = Abc_ObjId(pObj);
      if (rootIdx[id] >= 0) continue;
      int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
      if (stamp[f0] != D && stamp[f1] != D) continue;
      stamp[id] = D;
      tfoD[D].push_back(id);
      const word* a = stamp[f0] == D ? &simD[(size_t)f0 * W] : &sim[(size_t)f0 * W];
      const word* b = stamp[f1] == D ? &simD[(size_t)f1 * W] : &sim[(size_t)f1 * W];
      word ca = Abc_ObjFaninC0(pObj) ? ~(word)0 : 0;
      word cb = Abc_ObjFaninC1(pObj) ? ~(word)0 : 0;
      word* s = &simD[(size_t)id * W];
      for (int w = 0; w < W; w++) s[w] = (a[w] ^ ca) & (b[w] ^ cb);
    }
    std::fill(diff.begin(), diff.end(), 0);
    Abc_NtkForEachPo(pNtk, pObj, i) {
      int d = Abc_ObjFaninId0(pObj);
      if (stamp[d] != D) continue;
      poD[D].push_back(d);
      for (int w = 0; w < W; w++)
        diff[w] |= simD[(size_t)d * W + w] ^ sim[(size_t)d * W + w];
    }
    for (int u = 0; u < nU; u++) {
      if (!seen[u]) continue;
      for (int w = 0; w < W; w++)
        if (pat[(size_t)u * W + w] & diff[w]) {
          bad[u] |= 1u << (c0[u] ^ D);
          break;
        }
    }
  }

  // remaining SAT queries
  std::vector<char> needD(nC, 0);
  bool needSat = false;
  for (int u = 0; u < nU; u++) {
    if (!seen[u]) needSat = true;
    for (int D = 1; D < nC; D++) {
      if (poD[D].empty() || ((bad[u] >> (c0[u] ^ D)) & 1)) continue;
      needD[D] = 1;
      needSat = true;
    }
  }
  masks.assign(nU, 0);
  if (!needSat) {
    for (int u = 0; u < nU; u++) masks[u] = full & ~bad[u];
    return;
  }

  // cone of C: TFI of the leaves and of the POs observing a needed D
  std::vector<char> inCone(nObjs, 0);
  for (int j = 0; j < n; j++) stack.push_back(cut.U[j]);
  for (int D = 1; D < nC; D++)
    if (needD[D]) stack.insert(stack.end(), poD[D].begin(), poD[D].end());
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (inCone[id]) continue;
    inCone[id] = 1;
    Abc_Obj_t* pNode = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsNode(pNode) && !Abc_AigNodeIsConst(pNode)) {
      stack.push_back(Abc_ObjFaninId0(pNode));
      stack.push_back(Abc_ObjFaninId1(pNode));
    }
  }
  sat_solver* pSat = sat_solver_new();
  int nVars = 0;
  std::vector<int> varC(nObjs, -1);
  std::vector<int> cl;
  Abc_Obj_t* pConst = Abc_AigConst1(pNtk);
  if (inCone[Abc_ObjId(pConst)]) {
    varC[Abc_ObjId(pConst)] = nVars++;
    int lit = Abc_Var2Lit(varC[Abc_ObjId(pConst)], 0);
    sat_solver_setnvars(pSat, nVars);
    sat_solver_addclause(pSat, &lit, &lit + 1);
  }
  Abc_NtkForEachCi(pNtk, pObj, i) {
    if (inCone[Abc_ObjId(pObj)]) varC[Abc_ObjId(pObj)] = nVars++;
  }
  // AND gate x = a & b
  struct Local {
    static void And(sat_solver* s, int x, int a, int b) {
      int c1[2] = {Abc_LitNot(x), a}, c2[2] = {Abc_LitNot(x), b};
      int c3[3] = {x, Abc_LitNot(a), Abc_LitNot(b)};
      sat_solver_addclause(s, c1, c1 + 2);
      sat_solver_addclause(s, c2, c2 + 2);
      sat_solver_addclause(s, c3, c3 + 3);
    }
  };
  for (size_t j = 0; j < order.size(); j++) {
    pObj = order[j];
    int id = Abc_ObjId(pObj);
    if (!inCone[id]) continue;
    varC[id] = nVars++;
  }
  sat_solver_setnvars(pSat, nVars);
  for (size_t j = 0; j < order.size(); j++) {
    pObj = order[j];
    int id = Abc_ObjId(pObj);
    if (!inCone[id]) continue;
    Local::And(pSat, Abc_Var2Lit(varC[id], 0),
               Abc_Var2Lit(varC[Abc_ObjFaninId0(pObj)], Abc_ObjFaninC0(pObj)),
               Abc_Var2Lit(varC[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC1(pObj)));
  }
  // copy C'_D for each needed D; litD < 0 means "same as C"
  std::vector<int> muD(nC, -1), litD(nObjs, -1);
  for (int D = 1; D < nC; D++) {
    if (!needD[D]) continue;
    std::vector<int> touched;
    for (int j = 0; j < m; j++)
      // a flipped root outside the cone cannot reach an observing PO
      if (((D >> (m - 1 - j)) & 1) && inCone[cut.V[j]]) {
        litD[cut.V[j]] = Abc_Var2Lit(varC[cut.V[j]], 1);
        touched.push_back(cut.V[j]);
      }
    for (size_t t = 0; t < tfoD[D].size(); t++) {
      int id = tfoD[D][t];
      if (!inCone[id]) continue;
      pObj = Abc_NtkObj(pNtk, id);
      int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
      int a = litD[f0] >= 0 ? litD[f0] : Abc_Var2Lit(varC[f0], 0);
      int b = litD[f1] >= 0 ? litD[f1] : Abc_Var2Lit(varC[f1], 0);
      a = Abc_LitNotCond(a, Abc_ObjFaninC0(pObj));
      b = Abc_LitNotCond(b, Abc_ObjFaninC1(pObj));
      int x = Abc_Var2Lit(nVars++, 0);
      sat_solver_setnvars(pSat, nVars);
      Local::And(pSat, x, a, b);
      litD[id] = x;
      touched.push_back(id);
    }
    // e -> (C_d != C'_d), mu_D -> OR e  (PO complements cancel in the XOR)
    muD[D] = nVars++;
    cl.assign(1, Abc_Var2Lit(muD[D], 1));
    for (size_t t = 0; t < poD[D].size(); t++) {
      int d = poD[D][t];
      int a = Abc_Var2Lit(varC[d], 0), b = litD[d];
      int e = nVars++;
      sat_solver_setnvars(pSat, nVars);
      int c1[3] = {Abc_Var2Lit(e, 1), a, b};
      int c2[3] = {Abc_Var2Lit(e, 1), Abc_LitNot(a), Abc_LitNot(b)};
      sat_solver_addclause(pSat, c1, c1 + 3);
      sat_solver_addclause(pSat, c2, c2 + 3);
      cl.push_back(Abc_Var2Lit(e, 0));
    }
    sat_solver_setnvars(pSat, nVars);
    sat_solver_addclause(pSat, &cl[0], &cl[0] + cl.size());
    for (size_t t = 0; t < touched.size(); t++) litD[touched[t]] = -1;
  }

  std::vector<int> assump(n + 1);
  for (int u = 0; u < nU; u++) {
    for (int j = 0; j < n; j++)  // leaf with the smallest ID is the MSB
      assump[j] = Abc_Var2Lit(varC[cut.U[j]], !((u >> (n - 1 - j)) & 1));
    for (int D = 1; D < nC; D++) {
      unsigned c = c0[u] ^ D;
      if (poD[D].empty() || ((bad[u] >> c) & 1)) continue;
      assump[n] = Abc_Var2Lit(muD[D], 0);
      // cheap attempt first, then ABC's prover, then an unlimited solve
      int st = sat_solver_solve(pSat, &assump[0], &assump[0] + n + 1, 2000, 0, 0, 0);
      if (st == l_Undef) {
        int r = Lsv_KlIvyQuery(pNtk, order, inCone, cut, u, D, tfoD[D], poD[D]);
        st = r == 1 ? l_True : r == 0 ? l_False
                    : sat_solver_solve(pSat, &assump[0], &assump[0] + n + 1, 0, 0, 0, 0);
      }
      if (st != l_False)
        bad[u] |= 1u << c;
    }
    masks[u] = full & ~bad[u];
  }
  sat_solver_delete(pSat);
}

// ----------------------------------------------------------------------
// Search over S = V u I(U, V). For a KL cut, U = fanins(S) \ S, and V must
// contain R(S) = {x in S | x drives a PO, has a fanout outside S, or has no
// fanout}; any V with R(S) <= V <= S and |V| <= l is valid and has size |S|.
// Nodes are decided in reverse topological order, so when x is decided all
// its fanouts are known and both |R(S)| and |U| grow monotonically.
// ----------------------------------------------------------------------
struct Lsv_KlSearch_t {
  Abc_Ntk_t* pNtk;
  int k, l;
  bool fAll;
  std::vector<Abc_Obj_t*> order;  // AND nodes, topological
  std::vector<char> inS;
  std::vector<int> cnt;  // number of S nodes using the object as a fanin
  int leafCnt, outCnt, pending, sizeS;
  // maxVol[x]: max number of AND nodes in the cone of x over its k-feasible
  // cuts (0 if x has no non-trivial k-feasible cut, i.e., x can never be in S)
  std::vector<int> maxVol;
  std::vector<int> prefixMax;  // prefixMax[pos] = max maxVol of order[0..pos]
  int sumPend;                 // sum of maxVol over pending nodes
  int forcedPend;              // pending nodes with maxVol 0 (must be leaves)
  std::vector<int> posOf;      // object ID -> position in order
  // candidate generation for new roots
  std::vector<std::vector<int> > invIdx;   // obj ID -> positions of nodes
                                           // with a k-feasible cut using it
  std::vector<int> small1;                 // positions of nodes with a 1-cut
  std::vector<std::vector<int> > posByVol; // [t] = positions with maxVol >= t
  std::vector<int> candMark;
  // all non-trivial k-feasible cuts, flattened: cuts of node x are
  // [cutBeg[x], cutBeg[x + 1]) with leaves cutPool[cutOff[c] .. + cutLen[c]]
  std::vector<int> cutBeg, cutOff, cutLen, cutVol, cutPool;
  std::vector<int> markF;  // stamp: free leaves for a new root (set F)
  int fStamp;
  int candStamp;
  std::vector<int> pendList;   // IDs of pending nodes
  std::vector<int> pendIdx;    // object ID -> index in pendList
  // max-flow workspace for the leaf lower bound
  std::vector<char> vFlow;            // unit of flow through the vertex
  std::vector<unsigned char> eFlow;   // bit j: flow on the edge to fanin j
  std::vector<int> visIn, visOut;     // BFS stamps of the split vertices
  std::vector<int> parIn, parOut;     // BFS parents (encoded, see below)
  std::vector<int> touched, queue;
  int flowStamp;
  // depth budget r(x) of the region where a new leaf must appear
  std::vector<int> rVal, rStamp;
  std::vector<std::vector<int> > buckets;
  int rCur;
  std::vector<int> S;
  std::vector<int> markU, markBelow;
  int stamp;
  int best;
  std::vector<std::vector<int> > bestS;
};

static bool Lsv_KlNodeIsOutput(Lsv_KlSearch_t& p, Abc_Obj_t* pObj) {
  if (Abc_ObjFanoutNum(pObj) == 0) return true;
  Abc_Obj_t* pFo;
  int j;
  Abc_ObjForEachFanout(pObj, pFo, j) {
    if (!Abc_ObjIsNode(pFo) || !p.inS[Abc_ObjId(pFo)]) return true;
  }
  return false;
}

// (K3): every leaf has a path to a PI that avoids the other leaves
static bool Lsv_KlCheckLeaves(Lsv_KlSearch_t& p, std::vector<int>& U) {
  Abc_Ntk_t* pNtk = p.pNtk;
  U.clear();
  int s = ++p.stamp;
  for (size_t i = 0; i < p.S.size(); i++) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, p.S[i]);
    for (int j = 0; j < 2; j++) {
      Abc_Obj_t* pFan = Abc_ObjFanin(pObj, j);
      int f = Abc_ObjId(pFan);
      if (p.inS[f] || Abc_AigNodeIsConst(pFan) || p.markU[f] == s) continue;
      p.markU[f] = s;
      U.push_back(f);
    }
  }
  std::vector<int> stack;
  for (size_t i = 0; i < U.size(); i++) {
    Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, U[i]);
    if (Abc_ObjIsCi(pLeaf)) continue;
    int sb = ++p.stamp;
    bool found = false;
    stack.clear();
    stack.push_back(Abc_ObjFaninId0(pLeaf));
    stack.push_back(Abc_ObjFaninId1(pLeaf));
    while (!stack.empty() && !found) {
      int f = stack.back();
      stack.pop_back();
      if (p.markU[f] == s || p.markBelow[f] == sb) continue;
      p.markBelow[f] = sb;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, f);
      if (Abc_ObjIsCi(pObj)) {
        found = true;
      } else if (Abc_ObjIsNode(pObj) && !Abc_AigNodeIsConst(pObj)) {
        stack.push_back(Abc_ObjFaninId0(pObj));
        stack.push_back(Abc_ObjFaninId1(pObj));
      }
    }
    if (!found) return false;
  }
  std::sort(U.begin(), U.end());
  return true;
}

static void Lsv_KlRecord(Lsv_KlSearch_t& p) {
  if (p.sizeS == 0) return;
  if (!p.fAll && p.sizeS < p.best) return;
  std::vector<int> U;
  if (!Lsv_KlCheckLeaves(p, U)) return;
  if (!p.fAll && p.sizeS > p.best) {
    p.best = p.sizeS;
    p.bestS.clear();
  }
  p.bestS.push_back(p.S);
}

static inline void Lsv_KlPendAdd(Lsv_KlSearch_t& p, int f) {
  p.pending++;
  p.sumPend += p.maxVol[f];
  p.forcedPend += p.maxVol[f] == 0;
  p.pendIdx[f] = (int)p.pendList.size();
  p.pendList.push_back(f);
}

static inline void Lsv_KlPendRemove(Lsv_KlSearch_t& p, int f) {
  p.pending--;
  p.sumPend -= p.maxVol[f];
  p.forcedPend -= p.maxVol[f] == 0;
  int last = p.pendList.back(), idx = p.pendIdx[f];
  p.pendList[idx] = last;
  p.pendIdx[last] = idx;
  p.pendList.pop_back();
}

static void Lsv_KlInclude(Lsv_KlSearch_t& p, Abc_Obj_t* pObj, int isOut) {
  int id = Abc_ObjId(pObj);
  p.inS[id] = 1;
  p.S.push_back(id);
  p.sizeS++;
  p.outCnt += isOut;
  if (p.cnt[id] > 0) Lsv_KlPendRemove(p, id);
  for (int j = 0; j < 2; j++) {
    Abc_Obj_t* pFan = Abc_ObjFanin(pObj, j);
    int f = Abc_ObjId(pFan);
    if (Abc_AigNodeIsConst(pFan)) continue;
    if (p.cnt[f]++ == 0) {
      if (Abc_ObjIsCi(pFan)) {
        p.leafCnt++;  // PIs are never in S, so they are leaves right away
      } else {
        Lsv_KlPendAdd(p, f);
      }
    }
  }
}

static void Lsv_KlUninclude(Lsv_KlSearch_t& p, Abc_Obj_t* pObj, int isOut) {
  int id = Abc_ObjId(pObj);
  for (int j = 1; j >= 0; j--) {
    Abc_Obj_t* pFan = Abc_ObjFanin(pObj, j);
    int f = Abc_ObjId(pFan);
    if (Abc_AigNodeIsConst(pFan)) continue;
    if (--p.cnt[f] == 0) {
      if (Abc_ObjIsCi(pFan)) {
        p.leafCnt--;
      } else {
        Lsv_KlPendRemove(p, f);
      }
    }
  }
  if (p.cnt[id] > 0) Lsv_KlPendAdd(p, id);
  p.outCnt -= isOut;
  p.sizeS--;
  p.S.pop_back();
  p.inS[id] = 0;
}

// A vertex is a sink if, once reached, it must become a leaf (an uncounted
// PI or a node that cannot be in S). Counted PIs and forced pending nodes are
// leaves already, so paths through them are blocked.
static inline int Lsv_KlBaseKind(Lsv_KlSearch_t& p, Abc_Obj_t* pObj) {
  // 0: blocked, 1: sink, 2: regular
  if (Abc_AigNodeIsConst(pObj)) return 0;
  int id = Abc_ObjId(pObj);
  if (Abc_ObjIsCi(pObj)) return p.cnt[id] > 0 ? 0 : 1;
  if (p.maxVol[id] == 0) return p.cnt[id] > 0 ? 0 : 1;
  return 2;
}

// Along any path from a pending node f, the nodes before the first leaf are
// in S and inside the cone of a k-feasible cut of f, so the first leaf is
// among the first maxVol[f] + 1 nodes. With r(x) = max_f (maxVol[f] -
// dist(f, x)), a regular vertex with r(x) <= 0 can thus be treated as a sink,
// which keeps the flow computation local.
static void Lsv_KlComputeRegion(Lsv_KlSearch_t& p) {
  int s = ++p.rCur, rMax = 0;
  for (size_t j = 0; j < p.pendList.size(); j++) {
    int id = p.pendList[j], r = p.maxVol[id];
    if (r == 0) continue;
    if ((int)p.buckets.size() <= r) p.buckets.resize(r + 1);
    p.rStamp[id] = s;
    p.rVal[id] = r;
    p.buckets[r].push_back(id);
    rMax = std::max(rMax, r);
  }
  for (int r = rMax; r >= 1; r--) {
    std::vector<int>& b = p.buckets[r];
    for (size_t h = 0; h < b.size(); h++) {
      int id = b[h];
      if (p.rVal[id] != r) continue;  // stale entry
      Abc_Obj_t* pObj = Abc_NtkObj(p.pNtk, id);
      for (int j = 0; j < 2; j++) {
        Abc_Obj_t* pFan = Abc_ObjFanin(pObj, j);
        int f = Abc_ObjId(pFan);
        if (Lsv_KlBaseKind(p, pFan) != 2) continue;
        if (p.rStamp[f] == s && p.rVal[f] >= r - 1) continue;
        p.rStamp[f] = s;
        p.rVal[f] = r - 1;
        p.buckets[r - 1].push_back(f);
      }
    }
    b.clear();
  }
  if (!p.buckets.empty()) p.buckets[0].clear();
}

static inline int Lsv_KlFlowKind(Lsv_KlSearch_t& p, Abc_Obj_t* pObj) {
  int kind = Lsv_KlBaseKind(p, pObj);
  if (kind == 2 && p.rVal[Abc_ObjId(pObj)] <= 0) return 1;  // truncated
  return kind;
}

// Lower bound on the leaves still needed: every path from a pending node to
// a sink must contain a new leaf, so new leaves form a vertex cut. Computes
// the min vertex cut by augmenting paths, stopping once it exceeds budget.
static int Lsv_KlMinCut(Lsv_KlSearch_t& p, int budget) {
  Abc_Ntk_t* pNtk = p.pNtk;
  int flow = 0;
  p.touched.clear();
  Lsv_KlComputeRegion(p);
  // BFS over split vertices, coded as 2*id (in) and 2*id+1 (out).
  // parOut[v]: >= 0 came from v_in; < 0 came from u_in over the reverse of
  //            edge v_out -> u_in (fanin j of v), coded as -(2 + 4*u + j).
  // parIn[v]:  -1 from the source; 2*v+1 from v_out (reverse of v_in->v_out);
  //            >= 1e9 from u_out over edge u -> fanin j, coded 1e9 + 2*u + j.
  while (flow <= budget) {
    int s = ++p.flowStamp;
    p.queue.clear();
    for (size_t j = 0; j < p.pendList.size(); j++) {
      int id = p.pendList[j];
      if (p.maxVol[id] == 0) continue;  // forced, already counted
      p.visIn[id] = s;
      p.parIn[id] = -1;  // from source
      p.queue.push_back(2 * id);
    }
    int sinkVia = -1;  // id of the sink vertex (out side) that reached T
    for (size_t h = 0; h < p.queue.size() && sinkVia < 0; h++) {
      int code = p.queue[h], id = code >> 1, side = code & 1;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
      if (side == 0) {  // in-vertex
        if (!p.vFlow[id]) {  // in -> out
          if (p.visOut[id] != s) {
            p.visOut[id] = s;
            p.parOut[id] = 2 * id;  // from own in
            if (Lsv_KlFlowKind(p, pObj) == 1) {
              sinkVia = id;
              break;
            }
            p.queue.push_back(2 * id + 1);
          }
        }
        // reverse of a used edge u_out -> id_in (only exists if flow passes
        // through this vertex; flow from the source needs no cancelling)
        if (!p.vFlow[id]) continue;
        Abc_Obj_t* pFo;
        int k;
        Abc_ObjForEachFanout(pObj, pFo, k) {
          if (!Abc_ObjIsNode(pFo)) continue;
          int u = Abc_ObjId(pFo);
          for (int j = 0; j < 2; j++) {
            if (Abc_ObjFaninId(pFo, j) != id || !((p.eFlow[u] >> j) & 1))
              continue;
            if (p.visOut[u] == s) continue;
            p.visOut[u] = s;
            p.parOut[u] = -(2 + 4 * id + j);
            p.queue.push_back(2 * u + 1);
          }
        }
      } else {  // out-vertex
        if (p.vFlow[id] && p.visIn[id] != s) {  // reverse of in -> out
          p.visIn[id] = s;
          p.parIn[id] = 2 * id + 1;
          p.queue.push_back(2 * id);
        }
        if (Lsv_KlFlowKind(p, pObj) != 2) continue;
        for (int j = 0; j < 2; j++) {  // forward edges to fanins
          Abc_Obj_t* pFan = Abc_ObjFanin(pObj, j);
          int f = Abc_ObjId(pFan);
          if (Lsv_KlFlowKind(p, pFan) == 0 || p.visIn[f] == s) continue;
          p.visIn[f] = s;
          p.parIn[f] = 1000000000 + 2 * id + j;
          p.queue.push_back(2 * f);
        }
      }
    }
    if (sinkVia < 0) break;
    // augment along the parents
    flow++;
    int code = 2 * sinkVia + 1;
    while (true) {
      int id = code >> 1, side = code & 1;
      if (side == 1) {
        int par = p.parOut[id];
        if (par >= 0) {  // from own in: use the vertex
          p.vFlow[id] = 1;
          p.touched.push_back(id);
          code = 2 * id;
        } else {  // reverse edge u_out <- v_in: cancel flow on u -> v
          int v = (-par - 2) / 4, j = (-par - 2) % 4;
          p.eFlow[id] &= ~(1 << j);
          code = 2 * v;
        }
      } else {
        int par = p.parIn[id];
        if (par == -1) break;  // reached the source
        if (par >= 1000000000) {  // forward edge u_out -> id_in
          int u = (par - 1000000000) / 2, j = (par - 1000000000) % 2;
          p.eFlow[u] |= 1 << j;
          p.touched.push_back(u);
          code = 2 * u + 1;
        } else {  // reverse of own in -> out: cancel the vertex flow
          p.vFlow[id] = 0;
          code = 2 * id + 1;
        }
      }
    }
  }
  for (size_t i = 0; i < p.touched.size(); i++) {
    p.vFlow[p.touched[i]] = 0;
    p.eFlow[p.touched[i]] = 0;
  }
  return flow;
}

static inline bool Lsv_KlFeasible(Lsv_KlSearch_t& p) {
  int budget = p.k - p.leafCnt - p.forcedPend;
  if (budget < 0) return false;
  if (p.pending == p.forcedPend) return true;
  return Lsv_KlMinCut(p, budget) <= budget;
}

// Collects positions in (q, pos] (descending) that may start a new root.
// A new root j lies below every decided node, so its cone can share only
// counted PIs and forced pending nodes (the set F) with the current cut for
// free; every other leaf of j costs budget. If the budget b <= 1, j needs a
// k-feasible cut C with C n F != {} or |C| <= b. In max mode, j also needs a
// large enough maxVol.
static void Lsv_KlRootCandidates(Lsv_KlSearch_t& p, int pos, int q,
                                 std::vector<int>& cands) {
  cands.clear();
  int b = p.k - p.leafCnt - p.forcedPend;
  int base = p.sizeS + p.sumPend, more = p.l - p.outCnt - 1;
  // F: counted PIs and forced pending nodes
  std::vector<int> F;
  int sf = ++p.fStamp;
  for (size_t i = 0; i < p.S.size(); i++) {
    Abc_Obj_t* pObj = Abc_NtkObj(p.pNtk, p.S[i]);
    for (int j = 0; j < 2; j++) {
      int f = Abc_ObjFaninId(pObj, j);
      if (Abc_ObjIsCi(Abc_ObjFanin(pObj, j)) && p.markF[f] != sf) {
        p.markF[f] = sf;
        F.push_back(f);
      }
    }
  }
  for (size_t i = 0; i < p.pendList.size(); i++) {
    int f = p.pendList[i];
    if (p.maxVol[f] == 0 && p.markF[f] != sf) {
      p.markF[f] = sf;
      F.push_back(f);
    }
  }
  if (b <= 1) {
    int s = ++p.candStamp;
    for (size_t i = 0; i <= F.size(); i++) {
      const std::vector<int>& lst = i < F.size() ? p.invIdx[F[i]] : p.small1;
      if (i == F.size() && b == 0) break;
      std::vector<int>::const_iterator it =
          std::upper_bound(lst.begin(), lst.end(), q);
      for (; it != lst.end() && *it <= pos; ++it) {
        if (p.candMark[*it] == s) continue;
        p.candMark[*it] = s;
        cands.push_back(*it);
      }
    }
    std::sort(cands.rbegin(), cands.rend());
    return;
  }
  if (!p.fAll) {
    int t = p.best - base - (pos > 0 ? more * p.prefixMax[pos - 1] : 0);
    t = std::max(t, 1);
    if (t >= (int)p.posByVol.size()) return;
    const std::vector<int>& lst = p.posByVol[t];
    std::vector<int>::const_iterator lo =
        std::upper_bound(lst.begin(), lst.end(), q);
    std::vector<int>::const_iterator hi =
        std::upper_bound(lst.begin(), lst.end(), pos);
    while (hi != lo) cands.push_back(*--hi);
    return;
  }
  for (int j = pos; j > q; j--) cands.push_back(j);
}

// Largest cone of a cut C of node id with |C \ F| <= b (F marked by the
// current fStamp), or -1 if there is none; a new root needs such a cut.
static int Lsv_KlRootVolume(Lsv_KlSearch_t& p, int id, int b) {
  int best = -1;
  for (int c = p.cutBeg[id]; c < p.cutBeg[id + 1]; c++) {
    if (p.cutVol[c] <= best) continue;
    int cost = 0;
    const int* pLeaf = &p.cutPool[p.cutOff[c]];
    for (int j = 0; j < p.cutLen[c] && cost <= b; j++)
      cost += p.markF[pLeaf[j]] != p.fStamp;
    if (cost <= b) best = p.cutVol[c];
  }
  return best;
}

// decides order[pos], order[pos-1], ..., order[0]; all pending nodes are at
// positions <= pos. Non-pending nodes are either skipped (excluded for free)
// or become new roots, so the search jumps directly between them.
static void Lsv_KlSearch(Lsv_KlSearch_t& p, int pos) {
  if (!p.fAll) {  // upper bound on the final |S|
    int ub = p.sizeS + p.sumPend;
    if (p.outCnt < p.l && pos >= 0) ub += (p.l - p.outCnt) * p.prefixMax[pos];
    if (ub < p.best) return;
  }
  int q = -1;  // position of the topmost pending node
  for (size_t j = 0; j < p.pendList.size(); j++)
    q = std::max(q, p.posOf[p.pendList[j]]);
  if (q < 0) {
    Lsv_KlRecord(p);  // S is closed: exclude all remaining nodes
  } else {
    // decide the pending node order[q] (grow the current cone first, which
    // finds large cuts early and tightens the bound)
    Abc_Obj_t* pObj = p.order[q];
    int id = Abc_ObjId(pObj);
    int isOut = Lsv_KlNodeIsOutput(p, pObj);
    if (p.maxVol[id] > 0 && (!isOut || p.outCnt < p.l)) {
      Lsv_KlInclude(p, pObj, isOut);
      if (Lsv_KlFeasible(p)) Lsv_KlSearch(p, q - 1);
      Lsv_KlUninclude(p, pObj, isOut);
    }
    // exclude: it becomes a leaf
    Lsv_KlPendRemove(p, id);
    p.leafCnt++;
    if (Lsv_KlFeasible(p)) Lsv_KlSearch(p, q - 1);
    p.leafCnt--;
    Lsv_KlPendAdd(p, id);
  }
  // or start a new root at some position in (q, pos]
  if (p.outCnt < p.l && pos > q) {
    std::vector<int> cands;
    Lsv_KlRootCandidates(p, pos, q, cands);
    int base = p.sizeS + p.sumPend, more = p.l - p.outCnt - 1;
    int b = p.k - p.leafCnt - p.forcedPend;
    for (size_t c = 0; c < cands.size(); c++) {
      int j = cands[c];
      Abc_Obj_t* pObj = p.order[j];
      int vol = Lsv_KlRootVolume(p, Abc_ObjId(pObj), b);
      if (vol <= 0) continue;
      // this root adds at most vol nodes, later roots at most prefixMax each
      if (!p.fAll &&
          base + vol + (j > 0 ? more * p.prefixMax[j - 1] : 0) < p.best)
        continue;
      Lsv_KlInclude(p, pObj, 1);
      if (Lsv_KlFeasible(p)) Lsv_KlSearch(p, j - 1);
      Lsv_KlUninclude(p, pObj, 1);
    }
  }
}

// all irredundant k-feasible cuts (k <= 6) of the objects, as fixed-size
// records with a 64-bit signature for fast rejection and dominance checks
struct Lsv_KCut_t {
  word sign;
  int n;
  int leaf[6];
};

static inline bool Lsv_KCutSubset(const Lsv_KCut_t& a, const Lsv_KCut_t& b) {
  if (a.n > b.n || (a.sign & ~b.sign)) return false;
  int j = 0;
  for (int i = 0; i < a.n; i++) {
    while (j < b.n && b.leaf[j] < a.leaf[i]) j++;
    if (j == b.n || b.leaf[j] != a.leaf[i]) return false;
  }
  return true;
}

static void Lsv_KlEnumerateCuts(Abc_Ntk_t* pNtk,
                                const std::vector<Abc_Obj_t*>& order, int k,
                                std::vector<std::vector<Lsv_KCut_t> >& cuts) {
  Abc_Obj_t* pObj;
  int i;
  cuts.assign(Abc_NtkObjNumMax(pNtk), std::vector<Lsv_KCut_t>());
  Abc_NtkForEachCi(pNtk, pObj, i) {
    Lsv_KCut_t c;
    c.n = 1;
    c.leaf[0] = Abc_ObjId(pObj);
    c.sign = (word)1 << (c.leaf[0] & 63);
    cuts[c.leaf[0]].push_back(c);
  }
  for (size_t o = 0; o < order.size(); o++) {
    pObj = order[o];
    int id = Abc_ObjId(pObj);
    std::vector<Lsv_KCut_t>& res = cuts[id];
    const std::vector<Lsv_KCut_t>& c0 = cuts[Abc_ObjFaninId0(pObj)];
    const std::vector<Lsv_KCut_t>& c1 = cuts[Abc_ObjFaninId1(pObj)];
    for (size_t a = 0; a < c0.size(); a++) {
      for (size_t b = 0; b < c1.size(); b++) {
        const Lsv_KCut_t &x = c0[a], &y = c1[b];
        Lsv_KCut_t m;
        m.sign = x.sign | y.sign;
        if (__builtin_popcountll(m.sign) > k) continue;
        int ix = 0, iy = 0, n = 0;
        bool ok = true;
        while (ix < x.n || iy < y.n) {
          int v;
          if (iy == y.n || (ix < x.n && x.leaf[ix] < y.leaf[iy]))
            v = x.leaf[ix++];
          else if (ix == x.n || y.leaf[iy] < x.leaf[ix])
            v = y.leaf[iy++];
          else
            v = x.leaf[ix++], iy++;
          if (n == k) {
            ok = false;
            break;
          }
          m.leaf[n++] = v;
        }
        if (!ok) continue;
        m.n = n;
        bool dominated = false;
        for (size_t r = 0; r < res.size() && !dominated; r++)
          dominated = Lsv_KCutSubset(res[r], m);
        if (dominated) continue;
        size_t w = 0;
        for (size_t r = 0; r < res.size(); r++)
          if (!Lsv_KCutSubset(m, res[r])) res[w++] = res[r];
        res.resize(w);
        res.push_back(m);
      }
    }
    Lsv_KCut_t t;  // trivial cut
    t.n = 1;
    t.leaf[0] = id;
    t.sign = (word)1 << (id & 63);
    res.push_back(t);
  }
}

// emits (U, R u pick) and recursively adds up to `left` more extra roots
static void Lsv_KlExpandRoots(const std::vector<int>& rest, size_t from,
                              int left, std::vector<int>& pick,
                              const std::vector<int>& R,
                              const std::vector<int>& U, int size,
                              std::vector<Lsv_KlCut_t>& res) {
  Lsv_KlCut_t cut;
  cut.V = R;
  cut.V.insert(cut.V.end(), pick.begin(), pick.end());
  std::sort(cut.V.begin(), cut.V.end());
  cut.U = U;
  cut.size = size;
  res.push_back(cut);
  if (left == 0) return;
  for (size_t i = from; i < rest.size(); i++) {
    pick.push_back(rest[i]);
    Lsv_KlExpandRoots(rest, i + 1, left - 1, pick, R, U, size, res);
    pick.pop_back();
  }
}

// collects the maximum KL cuts (or all of them if fAll)
static void Lsv_KlEnumBySearch(Abc_Ntk_t* pNtk, int k, int l, bool fAll,
                               std::vector<Lsv_KlCut_t>& res,
                               std::vector<Abc_Obj_t*>& order) {
  Lsv_KlSearch_t p;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  p.pNtk = pNtk;
  p.k = k;
  p.l = l;
  p.fAll = fAll;
  p.inS.assign(nObjs, 0);
  p.cnt.assign(nObjs, 0);
  p.markU.assign(nObjs, 0);
  p.markBelow.assign(nObjs, 0);
  p.stamp = 0;
  p.leafCnt = p.outCnt = p.pending = p.sizeS = 0;
  p.best = 1;
  // topological order of all AND nodes (including dangling ones)
  std::vector<char> done(nObjs, 0);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    if (!Abc_AigNodeIsAnd(pObj) || done[Abc_ObjId(pObj)]) continue;
    std::vector<std::pair<Abc_Obj_t*, int> > stack;
    stack.push_back(std::make_pair(pObj, 0));
    while (!stack.empty()) {
      Abc_Obj_t* pCur = stack.back().first;
      int& j = stack.back().second;
      if (j < 2) {
        Abc_Obj_t* pFan = Abc_ObjFanin(pCur, j++);
        if (Abc_AigNodeIsAnd(pFan) && !done[Abc_ObjId(pFan)])
          stack.push_back(std::make_pair(pFan, 0));
        continue;
      }
      stack.pop_back();
      if (!done[Abc_ObjId(pCur)]) {
        done[Abc_ObjId(pCur)] = 1;
        p.order.push_back(pCur);
      }
    }
  }
  // cone volumes from the k-feasible cuts (minimal cuts give the largest
  // cones, and the part of S below a node is the cone of a minimal cut)
  {
    std::vector<std::vector<Lsv_KCut_t> > cuts;
    Lsv_KlEnumerateCuts(pNtk, p.order, k, cuts);
    p.maxVol.assign(nObjs, 0);
    p.invIdx.assign(nObjs, std::vector<int>());
    p.cutBeg.assign(nObjs + 1, 0);
    std::vector<int> stack;
    std::vector<std::vector<int> > cutIdx(nObjs);  // per node: flat indices
    for (size_t o = 0; o < p.order.size(); o++) {
      int id = Abc_ObjId(p.order[o]);
      const std::vector<Lsv_KCut_t>& cs = cuts[id];
      for (size_t c = 0; c < cs.size(); c++) {
        const Lsv_KCut_t& C = cs[c];
        if (C.n == 1 && C.leaf[0] == id) continue;  // trivial cut
        cutIdx[id].push_back((int)p.cutLen.size());
        p.cutOff.push_back((int)p.cutPool.size());
        p.cutLen.push_back(C.n);
        p.cutPool.insert(p.cutPool.end(), C.leaf, C.leaf + C.n);
        for (int j = 0; j < C.n; j++) {
          std::vector<int>& lst = p.invIdx[C.leaf[j]];
          if (lst.empty() || lst.back() != (int)o) lst.push_back((int)o);
        }
        if (C.n == 1 && (p.small1.empty() || p.small1.back() != (int)o))
          p.small1.push_back((int)o);
        int s = ++p.stamp;
        for (int j = 0; j < C.n; j++) p.markU[C.leaf[j]] = s;
        int vol = 0;
        stack.assign(1, id);
        p.markBelow[id] = s;
        while (!stack.empty()) {
          Abc_Obj_t* pCur = Abc_NtkObj(pNtk, stack.back());
          stack.pop_back();
          vol++;
          for (int j = 0; j < 2; j++) {
            Abc_Obj_t* pFan = Abc_ObjFanin(pCur, j);
            int f = Abc_ObjId(pFan);
            if (p.markU[f] == s || p.markBelow[f] == s) continue;
            if (!Abc_AigNodeIsAnd(pFan)) continue;
            p.markBelow[f] = s;
            stack.push_back(f);
          }
        }
        p.maxVol[id] = std::max(p.maxVol[id], vol);
        p.cutVol.push_back(vol);
      }
    }
    // regroup the flat cuts by object ID
    {
      std::vector<int> off, len, vol;
      for (int id = 0; id < nObjs; id++) {
        p.cutBeg[id] = (int)off.size();
        for (size_t c = 0; c < cutIdx[id].size(); c++) {
          off.push_back(p.cutOff[cutIdx[id][c]]);
          len.push_back(p.cutLen[cutIdx[id][c]]);
          vol.push_back(p.cutVol[cutIdx[id][c]]);
        }
      }
      p.cutBeg[nObjs] = (int)off.size();
      p.cutOff.swap(off);
      p.cutLen.swap(len);
      p.cutVol.swap(vol);
    }
    p.prefixMax.assign(p.order.size(), 0);
    for (size_t o = 0; o < p.order.size(); o++) {
      int v = p.maxVol[Abc_ObjId(p.order[o])];
      p.prefixMax[o] = o ? std::max(p.prefixMax[o - 1], v) : v;
    }
    int maxV = p.order.empty() ? 0 : p.prefixMax.back();
    p.posByVol.assign(maxV + 1, std::vector<int>());
    for (size_t o = 0; o < p.order.size(); o++) {
      int v = p.maxVol[Abc_ObjId(p.order[o])];
      for (int t = 1; t <= v; t++) p.posByVol[t].push_back((int)o);
    }
  }
  p.candMark.assign(p.order.size(), 0);
  p.candStamp = 0;
  p.markF.assign(nObjs, 0);
  p.fStamp = 0;
  p.sumPend = p.forcedPend = 0;
  p.pendIdx.assign(nObjs, -1);
  p.vFlow.assign(nObjs, 0);
  p.eFlow.assign(nObjs, 0);
  p.visIn.assign(nObjs, 0);
  p.visOut.assign(nObjs, 0);
  p.parIn.assign(nObjs, 0);
  p.parOut.assign(nObjs, 0);
  p.flowStamp = 0;
  p.rVal.assign(nObjs, 0);
  p.rStamp.assign(nObjs, 0);
  p.rCur = 0;
  p.posOf.assign(nObjs, -1);
  for (size_t o = 0; o < p.order.size(); o++)
    p.posOf[Abc_ObjId(p.order[o])] = (int)o;
  Lsv_KlSearch(p, (int)p.order.size() - 1);

  // expand each S into its KL cuts: V = R(S) plus optional extra roots
  res.clear();
  for (size_t c = 0; c < p.bestS.size(); c++) {
    std::vector<int>& S = p.bestS[c];
    for (size_t j = 0; j < S.size(); j++) p.inS[S[j]] = 1;
    std::vector<int> U, R, rest;
    p.S = S;
    Lsv_KlCheckLeaves(p, U);
    for (size_t j = 0; j < S.size(); j++) {
      if (Lsv_KlNodeIsOutput(p, Abc_NtkObj(pNtk, S[j])))
        R.push_back(S[j]);
      else
        rest.push_back(S[j]);
    }
    for (size_t j = 0; j < S.size(); j++) p.inS[S[j]] = 0;
    // V = R plus any subset of the rest with at most l - |R| elements
    std::vector<int> pick;
    Lsv_KlExpandRoots(rest, 0, l - (int)R.size(), pick, R, U, (int)S.size(),
                      res);
  }
  order.swap(p.order);
}

void Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l, bool fAll, bool fNoFlex) {
  std::vector<Lsv_KlCut_t> cuts;
  std::vector<Abc_Obj_t*> order;
  Lsv_KlEnumBySearch(pNtk, k, l, fAll, cuts, order);
  std::vector<unsigned> masks;
  std::vector<word> sim;
  if (!fNoFlex && !cuts.empty()) Lsv_KlSimulate(pNtk, order, sim);
  for (size_t c = 0; c < cuts.size(); c++) {
    const Lsv_KlCut_t& cut = cuts[c];
    if (fNoFlex)
      masks.clear();
    else
      Lsv_KlCutFlex(pNtk, order, sim, cut, masks);
    for (size_t j = 0; j < cut.V.size(); j++)
      printf(j ? " %d" : "%d", cut.V[j]);
    printf(":");
    for (size_t j = 0; j < cut.U.size(); j++) printf(" %d", cut.U[j]);
    printf(":");
    for (size_t j = 0; j < masks.size(); j++) printf(" %X", masks[j]);
    if (fAll) printf("  (size %d)", cut.size);
    printf("\n");
  }
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l;
  bool fAll = false, fNoFlex = false;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "anh")) != EOF) {
    switch (c) {
      case 'n':
        fNoFlex = true;
        break;
      case 'a':
        fAll = true;
        break;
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (argc != globalUtilOptind + 2) goto usage;
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > 6 || l < 1 || l > 4) {
    Abc_Print(-1, "Require 1 <= k <= 6 and 1 <= l <= 4.\n");
    return 1;
  }
  Lsv_NtkKlFlex(pNtk, k, l, fAll, fNoFlex);
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-anh] <k> <l>\n");
  Abc_Print(-2, "\t        enumerate the maximum KL cuts (|U| <= k, |V| <= l)\n");
  Abc_Print(-2, "\t        and print their flexibilities\n");
  Abc_Print(-2, "\t-a    : (debug) print all KL cuts with their sizes\n");
  Abc_Print(-2, "\t-n    : (debug) skip the flexibility computation\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
