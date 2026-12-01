// PA2: lsv_kl_flex <k> <l>
// Enumerate KL cuts, keep the maximum ones, and compute their flexibility.
//
// Layout of this file
//   Part A  (pure C++)  : a light copy of the AIG (KlGraph), k-feasible cut
//                         enumeration, KL-cut enumeration + checks (K1)-(K4).
//   Part B  (ABC + SAT) : extracting KlGraph from an Abc_Ntk_t, building the
//                         miter of Fig. 2 as an Aig_Man_t, querying the SAT
//                         solver, printing, and registering the command.
// Part A has no ABC dependency so it can be unit-tested on its own
// (compile with -DKLFLEX_STANDALONE).

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <set>
#include <vector>

#ifndef KLFLEX_STANDALONE
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"
#endif

typedef std::vector<int> IntVec;

// ============================================================================
// Part A: graph + KL-cut enumeration (no ABC)
// ============================================================================

enum { KL_NONE = 0, KL_CONST = 1, KL_PI = 2, KL_AND = 3 };

struct KlGraph {
  int nObjs;                       // object IDs are 0 .. nObjs-1
  std::vector<int> type;           // KL_NONE / KL_CONST / KL_PI / KL_AND
  std::vector<int> fanin0, fanin1; // AND fanin IDs
  std::vector<char> compl0, compl1;
  std::vector<IntVec> fanouts;     // AND fanouts of each node (not POs)
  std::vector<char> drivesPo;      // 1 if the node drives some PO
  IntVec pis;                      // PI IDs in PI order
  IntVec poDriver;                 // PO driver ID, in PO order
  std::vector<char> poCompl;       // PO complemented?
  IntVec andTopo;                  // AND nodes, fanins before fanouts
  IntVec andSorted;                // AND nodes, ascending ID
  int constId;                     // ID of constant-1 node (or -1)

  void init(int n) {
    nObjs = n;
    type.assign(n, KL_NONE);
    fanin0.assign(n, -1);
    fanin1.assign(n, -1);
    compl0.assign(n, 0);
    compl1.assign(n, 0);
    fanouts.assign(n, IntVec());
    drivesPo.assign(n, 0);
    pis.clear();
    poDriver.clear();
    poCompl.clear();
    andTopo.clear();
    andSorted.clear();
    constId = -1;
  }
};

struct KlCut {
  IntVec roots;   // V, ascending
  IntVec leaves;  // U, ascending
  int size;       // |V| + |interior|
};

// ---------------------------------------------------------------- Step 1a
// All k-feasible cuts of every node (PA1 style, no dominance pruning, so that
// every "leaves reached from v" set of a KL cut is guaranteed to appear).
static void KlEnumNodeCuts(const KlGraph& g, int k,
                           std::vector<std::vector<IntVec> >& cuts) {
  cuts.assign(g.nObjs, std::vector<IntVec>());
  for (int i = 0; i < g.nObjs; i++) {
    if (g.type[i] == KL_PI) cuts[i].push_back(IntVec(1, i));
    if (g.type[i] == KL_CONST) cuts[i].push_back(IntVec());  // empty cut
  }
  IntVec tmp;
  for (size_t t = 0; t < g.andTopo.size(); t++) {
    int n = g.andTopo[t];
    std::set<IntVec> uniq;
    uniq.insert(IntVec(1, n));  // trivial cut
    const std::vector<IntVec>& A = cuts[g.fanin0[n]];
    const std::vector<IntVec>& B = cuts[g.fanin1[n]];
    for (size_t a = 0; a < A.size(); a++)
      for (size_t b = 0; b < B.size(); b++) {
        tmp.clear();
        std::set_union(A[a].begin(), A[a].end(), B[b].begin(), B[b].end(),
                       std::back_inserter(tmp));
        if ((int)tmp.size() <= k) uniq.insert(tmp);
      }
    cuts[n].assign(uniq.begin(), uniq.end());
  }
}

// ---------------------------------------------------------------- Step 1b
// Checking one candidate (V, U) against (K2)-(K4).
struct KlChecker {
  const KlGraph& g;
  std::vector<int> stU, stV, stVis, stInt, stReach, stPath;
  int epoch, pathEpoch;
  IntVec stack, interior;

  explicit KlChecker(const KlGraph& gr)
      : g(gr),
        stU(gr.nObjs, 0), stV(gr.nObjs, 0), stVis(gr.nObjs, 0),
        stInt(gr.nObjs, 0), stReach(gr.nObjs, 0), stPath(gr.nObjs, 0),
        epoch(0), pathEpoch(0) {}

  // Does node u have a path to a PI that avoids all leaves (other than u)?
  bool LeafHasFreePath(int u) {
    if (g.type[u] == KL_PI) return true;
    pathEpoch++;
    stack.clear();
    stack.push_back(u);
    stPath[u] = pathEpoch;
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      int fs[2] = {g.fanin0[w], g.fanin1[w]};
      for (int j = 0; j < 2; j++) {
        int f = fs[j];
        if (stU[f] == epoch) continue;        // blocked by another leaf
        if (g.type[f] == KL_PI) return true;
        if (g.type[f] != KL_AND) continue;    // constant
        if (stPath[f] == pathEpoch) continue;
        stPath[f] = pathEpoch;
        stack.push_back(f);
      }
    }
    return false;
  }

  // Returns the size of the KL cut, or -1 if (V, U) is not a KL cut.
  int Check(const IntVec& V, const IntVec& U) {
    epoch++;
    for (size_t i = 0; i < U.size(); i++) stU[U[i]] = epoch;
    for (size_t i = 0; i < V.size(); i++) {
      if (stU[V[i]] == epoch) return -1;      // (K1) U and V disjoint
      stV[V[i]] = epoch;
    }
    // (K2): traverse from the roots towards the PIs, stopping at leaves.
    interior.clear();
    stack.clear();
    for (size_t i = 0; i < V.size(); i++) {
      stVis[V[i]] = epoch;
      stack.push_back(V[i]);
    }
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      int fs[2] = {g.fanin0[w], g.fanin1[w]};
      for (int j = 0; j < 2; j++) {
        int f = fs[j];
        if (stU[f] == epoch) { stReach[f] = epoch; continue; }
        if (g.type[f] == KL_PI) return -1;    // a path escapes the cut
        if (g.type[f] != KL_AND) continue;    // constant
        if (stVis[f] == epoch) continue;
        stVis[f] = epoch;
        stack.push_back(f);
        if (stV[f] != epoch) {                // roots are not interior
          stInt[f] = epoch;
          interior.push_back(f);
        }
      }
    }
    // (K3): every leaf is reached and continues freely to a PI.
    for (size_t i = 0; i < U.size(); i++) {
      if (stReach[U[i]] != epoch) return -1;
      if (!LeafHasFreePath(U[i])) return -1;
    }
    // (K4): interior nodes only feed interior nodes or roots, never POs.
    for (size_t i = 0; i < interior.size(); i++) {
      int w = interior[i];
      if (g.drivesPo[w]) return -1;
      const IntVec& fo = g.fanouts[w];
      for (size_t j = 0; j < fo.size(); j++)
        if (stInt[fo[j]] != epoch && stV[fo[j]] != epoch) return -1;
    }
    return (int)(V.size() + interior.size());
  }
};

// ---------------------------------------------------------------- Step 1c
// Combine nontrivial cuts of up to l distinct AND nodes; keep max-size cuts.
struct KlEnumerator {
  const KlGraph& g;
  int k, l;
  std::vector<std::vector<IntVec> > cuts;
  KlChecker checker;
  std::set<IntVec> seen;           // key = V, -1, U
  std::vector<KlCut> best;
  int bestSize;
  IntVec V;

  KlEnumerator(const KlGraph& gr, int k_, int l_)
      : g(gr), k(k_), l(l_), checker(gr), bestSize(0) {}

  void Consider(const IntVec& U) {
    IntVec key(V);
    key.push_back(-1);
    key.insert(key.end(), U.begin(), U.end());
    if (!seen.insert(key).second) return;    // duplicate
    int size = checker.Check(V, U);
    if (size < 0 || size < bestSize) return;
    if (size > bestSize) { bestSize = size; best.clear(); }
    KlCut c;
    c.roots = V;
    c.leaves = U;
    c.size = size;
    best.push_back(c);
  }

  static bool Contains(const IntVec& s, int x) {
    return std::binary_search(s.begin(), s.end(), x);
  }

  // V holds the roots chosen so far (ascending); U is the union of their cuts.
  void Rec(size_t start, const IntVec& U) {
    IntVec newU;
    for (size_t t = start; t < g.andSorted.size(); t++) {
      int v = g.andSorted[t];
      if (Contains(U, v)) continue;          // v is already a leaf
      const std::vector<IntVec>& cv = cuts[v];
      V.push_back(v);                        // keeps V ascending
      for (size_t c = 0; c < cv.size(); c++) {
        if (cv[c].size() == 1 && cv[c][0] == v) continue;  // trivial cut
        newU.clear();
        std::set_union(U.begin(), U.end(), cv[c].begin(), cv[c].end(),
                       std::back_inserter(newU));
        if ((int)newU.size() > k || newU.empty()) continue;
        bool clash = false;                  // a leaf may not be a root
        for (size_t i = 0; i < V.size() && !clash; i++)
          clash = Contains(newU, V[i]);
        if (clash) continue;
        Consider(newU);
        if ((int)V.size() < l) Rec(t + 1, newU);
      }
      V.pop_back();
    }
  }

  void Run() {
    KlEnumNodeCuts(g, k, cuts);
    Rec(0, IntVec());
  }
};

// Roots are enumerated in ascending ID order so that V comes out sorted.
static void KlSortAnds(KlGraph& g) {
  g.andSorted = g.andTopo;
  std::sort(g.andSorted.begin(), g.andSorted.end());
}

// ============================================================================
// Part B: ABC interface + SAT
// ============================================================================
#ifndef KLFLEX_STANDALONE

static void KlBuildGraph(Abc_Ntk_t* pNtk, KlGraph& g) {
  g.init(Abc_NtkObjNumMax(pNtk));
  Abc_Obj_t* pObj;
  int i;
  Abc_Obj_t* pConst = Abc_AigConst1(pNtk);
  g.constId = Abc_ObjId(pConst);
  g.type[g.constId] = KL_CONST;
  Abc_NtkForEachPi(pNtk, pObj, i) {
    g.type[Abc_ObjId(pObj)] = KL_PI;
    g.pis.push_back(Abc_ObjId(pObj));
  }
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 0);
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    int id = Abc_ObjId(pObj);
    g.type[id] = KL_AND;
    g.fanin0[id] = Abc_ObjFaninId0(pObj);
    g.fanin1[id] = Abc_ObjFaninId1(pObj);
    g.compl0[id] = (char)Abc_ObjFaninC0(pObj);
    g.compl1[id] = (char)Abc_ObjFaninC1(pObj);
    g.andTopo.push_back(id);
  }
  Vec_PtrFree(vNodes);
  // Fanouts: also count AND nodes that are not in the DFS (dangling ones)
  // so that (K4) sees every reader of an interior node.
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (g.type[id] != KL_AND) {  // dangling AND node, not reachable from POs
      g.type[id] = KL_AND;
      g.fanin0[id] = Abc_ObjFaninId0(pObj);
      g.fanin1[id] = Abc_ObjFaninId1(pObj);
      g.compl0[id] = (char)Abc_ObjFaninC0(pObj);
      g.compl1[id] = (char)Abc_ObjFaninC1(pObj);
      g.andTopo.push_back(id);
    }
    g.fanouts[g.fanin0[id]].push_back(id);
    g.fanouts[g.fanin1[id]].push_back(id);
  }
  Abc_NtkForEachPo(pNtk, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    g.poDriver.push_back(d);
    g.poCompl.push_back((char)Abc_ObjFaninC0(pObj));
    g.drivesPo[d] = 1;
  }
  KlSortAnds(g);
}

// Builds the miter of Fig. 2 for cut (U, V) and returns the 2^n masks.
//   CIs : X (|X| PIs of N), then p_1..p_m
//   COs : mu, then u_1..u_n (leaf values in copy C)
static void KlComputeFlex(const KlGraph& g, const KlCut& cut,
                          std::vector<unsigned>& masks) {
  const int n = (int)cut.leaves.size();
  const int m = (int)cut.roots.size();
  const unsigned full = (m >= 5) ? 0xFFFFFFFFu : ((1u << (1u << m)) - 1u);
  masks.assign(1u << n, full);

  Aig_Man_t* pMan = Aig_ManStart(g.nObjs * 2 + 100);
  std::vector<Aig_Obj_t*> c1(g.nObjs, (Aig_Obj_t*)NULL);  // copy C
  std::vector<Aig_Obj_t*> c2(g.nObjs, (Aig_Obj_t*)NULL);  // copy C'
  if (g.constId >= 0) c1[g.constId] = c2[g.constId] = Aig_ManConst1(pMan);
  for (size_t i = 0; i < g.pis.size(); i++)
    c1[g.pis[i]] = c2[g.pis[i]] = Aig_ObjCreateCi(pMan);
  std::vector<Aig_Obj_t*> pRoot(m);
  for (int j = 0; j < m; j++) pRoot[j] = Aig_ObjCreateCi(pMan);

  std::vector<int> rootIdx(g.nObjs, -1);
  for (int j = 0; j < m; j++) rootIdx[cut.roots[j]] = j;

  for (size_t t = 0; t < g.andTopo.size(); t++) {
    int id = g.andTopo[t];
    int a = g.fanin0[id], b = g.fanin1[id];
    c1[id] = Aig_And(pMan, Aig_NotCond(c1[a], g.compl0[id]),
                     Aig_NotCond(c1[b], g.compl1[id]));
    if (rootIdx[id] >= 0)
      c2[id] = pRoot[rootIdx[id]];           // root forced to new PI p_j
    else  // structural hashing shares logic outside the fanout of V
      c2[id] = Aig_And(pMan, Aig_NotCond(c2[a], g.compl0[id]),
                       Aig_NotCond(c2[b], g.compl1[id]));
  }
  Aig_Obj_t* pMu = Aig_ManConst0(pMan);
  for (size_t i = 0; i < g.poDriver.size(); i++) {
    int d = g.poDriver[i];
    Aig_Obj_t* pZ = Aig_NotCond(c1[d], g.poCompl[i]);
    Aig_Obj_t* pZf = Aig_NotCond(c2[d], g.poCompl[i]);
    pMu = Aig_Or(pMan, pMu, Aig_Exor(pMan, pZ, pZf));
  }
  Aig_ObjCreateCo(pMan, pMu);
  for (int i = 0; i < n; i++) Aig_ObjCreateCo(pMan, c1[cut.leaves[i]]);
  Aig_ManCleanup(pMan);

  // No CO is asserted: all 1+n outputs get free variables.
  Cnf_Dat_t* pCnf = Cnf_Derive(pMan, Aig_ManCoNum(pMan));
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
  if (pSat != NULL) {
    const int nX = (int)g.pis.size();
    int varMu = pCnf->pVarNums[Aig_ManCo(pMan, 0)->Id];
    std::vector<int> varU(n), varP(m);
    for (int i = 0; i < n; i++)
      varU[i] = pCnf->pVarNums[Aig_ManCo(pMan, 1 + i)->Id];
    for (int j = 0; j < m; j++)
      varP[j] = pCnf->pVarNums[Aig_ManCi(pMan, nX + j)->Id];

    std::vector<int> lits(n + m + 1);
    for (unsigned u = 0; u < (1u << n); u++) {
      // leaf with smallest ID = MSB of u
      for (int i = 0; i < n; i++) {
        int bit = (u >> (n - 1 - i)) & 1;
        lits[i] = Abc_Var2Lit(varU[i], !bit);
      }
      // Question 1: is u produced at all?
      int r = sat_solver_solve(pSat, &lits[0], &lits[0] + n, 0, 0, 0, 0);
      if (r == l_False) continue;            // SDC: A(u) = all of B^m
      // Question 2: for each c, can forcing V <- c be observed?
      unsigned mask = 0;
      for (unsigned c = 0; c < (1u << m); c++) {
        for (int j = 0; j < m; j++) {
          int bit = (c >> (m - 1 - j)) & 1;
          lits[n + j] = Abc_Var2Lit(varP[j], !bit);
        }
        lits[n + m] = Abc_Var2Lit(varMu, 0);  // mu = 1
        r = sat_solver_solve(pSat, &lits[0], &lits[0] + n + m + 1, 0, 0, 0, 0);
        if (r == l_False) mask |= (1u << c);  // unobservable => allowed
      }
      masks[u] = mask;
    }
    sat_solver_delete(pSat);
  }
  Cnf_DataFree(pCnf);
  Aig_ManStop(pMan);
}

static void Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  KlGraph g;
  KlBuildGraph(pNtk, g);
  KlEnumerator e(g, k, l);
  e.Run();
  std::vector<unsigned> masks;
  for (size_t i = 0; i < e.best.size(); i++) {
    const KlCut& c = e.best[i];
    KlComputeFlex(g, c, masks);
    for (size_t j = 0; j < c.roots.size(); j++)
      printf(j ? " %d" : "%d", c.roots[j]);
    printf(":");
    for (size_t j = 0; j < c.leaves.size(); j++) printf(" %d", c.leaves[j]);
    printf(":");
    for (size_t j = 0; j < masks.size(); j++) printf(" %X", masks[j]);
    printf("\n");
  }
}

static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
    switch (c) {
      case 'h':
      default:
        goto usage;
    }
  }
  if (argc - globalUtilOptind != 2) goto usage;
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || l < 1) goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG. Run \"strash\" first.\n");
    return 1;
  }
  Lsv_NtkKlFlex(pNtk, k, l);
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : maximum number of leaves\n");
  Abc_Print(-2, "\t<l>   : maximum number of roots\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

// Self-registration (independent of the initializer in lsvCmd.cpp).
static void KlFlexInit(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}
static void KlFlexDestroy(Abc_Frame_t* pAbc) {}
static Abc_FrameInitializer_t klFlexInitializer = {KlFlexInit, KlFlexDestroy};
struct KlFlexRegistration {
  KlFlexRegistration() { Abc_FrameAddInitializer(&klFlexInitializer); }
} klFlexRegistration;

#endif  // KLFLEX_STANDALONE
