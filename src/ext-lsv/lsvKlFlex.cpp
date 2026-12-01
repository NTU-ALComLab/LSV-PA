/**
 * LSV PA2 - KL cut flexibility
 *   lsv_kl_flex <k> <l> : find all maximum KL cuts (|U| <= k leaves, |V| <= l
 *                         roots) of the current AIG and print the flexibility
 *                         relation of each of them.
 *
 * Overview
 * --------
 * Let M be the set of nodes "inside" a KL cut (roots + interior), i.e. the
 * nodes visited by a traversal from the roots towards the PIs that stops at
 * the leaves.  A KL cut is fully described by (M, V): the leaves are
 * U = fanins(M) \ M, and V has to contain every node of M that is visible
 * from outside (a fanout outside M, a PO fanout, or no fanout at all).  The
 * size of the cut is |M|.  Hence the task is to find all node sets M of
 * maximum cardinality such that
 *     |fanins(M) \ M| <= k,   |visible nodes of M| <= l,   (K3) holds,
 * and to print every root set V with  visible(M) <= V <= M,  |V| <= l.
 *
 * Step 1  Irredundant k-feasible cuts of every node (as in PA1).
 * Step 2  All *connected* regions M (connected through fanin edges inside M)
 *         by a duplicate-free search: start from the top-most root with one
 *         of its cuts and repeatedly add another root whose cone covers a
 *         fanout that escapes from the current region.  The search is pruned
 *         with a bound on what a partial region can still grow to.
 * Step 3  A general M is a union of non-touching connected regions; the best
 *         unions are found by a branch-and-bound over the region list.
 * Step 4  Flexibility of every maximum M.  A root that is not visible cannot
 *         influence any PO once the visible roots are forced, so only the
 *         visible roots B matter and the lines of all V follow from A_B(u).
 *         A_B is computed by
 *           - bit-parallel simulation of the network with the roots forced
 *             (exhaustive, hence exact, when the network has few PIs),
 *           - exhaustive simulation of the fanin cone of the leaves for the
 *             leaf patterns that never occur,
 *           - local arguments for "this root value is allowed",
 *           - and SAT (incremental, with assumptions) for whatever is left.
 */
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"
#include "sat/cadical/cadicalSolver.h"
#include "sat/cadical/ccadical.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace {

const int KMAX = 6;  // max number of leaves (2^6 leaf patterns fit in 64 bits)
const int LMAX = 6;  // max number of roots  (2^6 root patterns fit in 64 bits)

struct Cut {
  int leaf[KMAX];  // node IDs, ascending
  int n;
  uint64_t sig;  // bloom signature: bit (id & 63)
};

// A connected region: the nodes reachable from `top` when stopping at `leaf`.
struct Region {
  int size;            // number of nodes inside
  unsigned char b;     // number of visible nodes (mandatory roots)
  unsigned char n;     // number of leaves
  unsigned char nt;    // number of tops
  int leaf[KMAX];      // ascending IDs
  int top[LMAX];
};

struct Solution {
  int cnt;
  int idx[LMAX];
};

inline int popcount64(uint64_t x) { return __builtin_popcountll(x); }

struct HeapByPos {
  const std::vector<int>& p;
  explicit HeapByPos(const std::vector<int>& pp) : p(pp) {}
  bool operator()(int a, int b) const { return p[a] > p[b]; }  // min-heap on pos
};
struct LessByPos {
  const std::vector<int>& p;
  explicit LessByPos(const std::vector<int>& pp) : p(pp) {}
  bool operator()(int a, int b) const { return p[a] < p[b]; }
};

// Thin wrapper around the two SAT solvers of ABC that are used here.
struct SatBox {
  int kind;  // 0 = sat_solver (bsat), 1 = CaDiCaL
  sat_solver* b;
  cadical_solver* c;
  SatBox() : kind(1), b(NULL), c(NULL) {}
  void destroy() {
    if (b) sat_solver_delete(b);
    if (c) cadical_solver_delete(c);
    b = NULL, c = NULL;
  }
  void create(int k) {
    destroy();
    kind = k;
    if (kind == 0) {
      b = sat_solver_new();
    } else {
      c = cadical_solver_new();
      // CaDiCaL may introduce variables of its own (bounded variable
      // addition), which would collide with the variables that are numbered
      // here by hand: switch that off (and see firstFreeVar below).
      ccadical_set_option((CCaDiCaL*)c->p, "factor", 0);
    }
  }
  // smallest variable index that is certainly unused, given our own count n
  int firstFreeVar(int n) {
    if (kind == 1) n = std::max(n, ccadical_vars((CCaDiCaL*)c->p));
    return n;
  }
  void setNVars(int n) {
    if (kind == 0)
      sat_solver_setnvars(b, n);
    else
      cadical_solver_setnvars(c, n);
  }
  void addClause(int* lits, int n) {
    if (kind == 0)
      sat_solver_addclause(b, lits, lits + n);
    else
      cadical_solver_addclause(c, lits, lits + n);
  }
  // 1 = SAT, -1 = UNSAT, 0 = conflict limit reached (confLimit > 0 only)
  int solve(int* lits, int n, int confLimit = 0) {
    if (kind == 0) return sat_solver_solve(b, lits, lits + n, confLimit, 0, 0, 0);
    return cadical_solver_solve(c, lits, lits + n, confLimit, 0, 0, 0);
  }
  int value(int v) {
    if (kind == 0) return sat_solver_var_value(b, v);
    return cadical_solver_get_var_value(c, v);
  }
};

// A SAT solver together with the bookkeeping of what has been loaded into it.
struct SatCtx {
  SatBox sat;
  bool live;
  int nVars;
  int actVar;  // activation variable of the current cut (-1: none)
  int guard;   // literal put into every clause of the current cut (-1: none)
  unsigned netStamp, cutStamp;
  std::vector<unsigned> cnfMark, cnfFull;  // == netStamp: clauses of the node / of its whole cone loaded
  std::vector<unsigned> cpyMark, dvMark;   // == cutStamp: copy clauses / difference variable exist
  std::vector<int> copyVar, dvVar;
  SatCtx() : live(false), nVars(0), actVar(-1), guard(-1), netStamp(0), cutStamp(0) {}
  void init(int n) {
    cnfMark.assign(n, 0);
    cnfFull.assign(n, 0);
    cpyMark.assign(n, 0);
    dvMark.assign(n, 0);
    copyVar.assign(n, 0);
    dvVar.assign(n, 0);
  }
};

class KlFlex {
 public:
  KlFlex(Abc_Ntk_t* pNtk, int k, int l, bool fNoExh, bool fNoLocal, int satKind, bool fVerbose)
      : K(k), L(l), fNoExh_(fNoExh), fNoLocal_(fNoLocal), fVerbose_(fVerbose), cx(NULL), satKind_(satKind) {
    buildGraph(pNtk);
  }
  ~KlFlex() {
    gs_.sat.destroy();
    ls_.sat.destroy();
  }
  void run();

 private:
  // ---- parameters ----
  int K, L;
  bool fNoExh_, fNoLocal_, fVerbose_;

  // ---- graph ----
  int nObj;
  int constId;
  std::vector<int> f0, f1;           // fanin IDs of AND nodes
  std::vector<char> c0, c1;          // fanin complement flags
  std::vector<char> isAnd, poFan;    // AND node? drives a PO?
  std::vector<int> foBeg, foAdj;     // AND fanouts (CSR)
  std::vector<int> pos;              // topological position
  std::vector<int> order;            // AND nodes in topological order
  std::vector<int> pis;              // CI IDs
  void buildGraph(Abc_Ntk_t* pNtk);

  // ---- cuts ----
  std::vector<Cut> pool;
  std::vector<int> cb, ce;  // cuts of node v: pool[cb[v] .. ce[v])
  void enumCuts();
  bool mergeCuts(const Cut& a, const Cut& b, Cut& out) const;

  // ---- region search ----
  std::vector<char> inM, isLeaf, isTop, banned;
  std::vector<int> Mst, Ulist, tops;
  std::vector<std::pair<int, int> > coverDec;  // (covered node, its min top)
  int seedPos;
  std::vector<uint64_t> vis, cutMark, bfsMark, k3Mark;  // traversal stamps
  uint64_t visStamp, cutStamp, bfsStamp, k3Stamp;       // (64 bits: the search uses billions)
  std::vector<int> stk, coneBuf, candQueue;
  bool coneTopOk;
  std::vector<Region> regs;
  long long nStates;
  int Lcur;      // root limit of the current search pass
  bool fStore;   // store the regions (last pass) or only look for a bound
  int coneMax;   // largest cone of any (node, cut) pair
  int lbBest;    // size of the largest region found so far (a lower bound of the optimum)
  void enumRegions(int lp, bool store);
  void explore();
  void genCandidates(int y, std::vector<std::pair<int, int> >& out);
  bool coneCheck(int p, const Cut& C, int y);
  bool k3ok(const int* U, int n);
  void record(int forced);

  // ---- combination ----
  std::vector<int> byN[KMAX + 1];
  std::vector<int> lfBeg, lfAdj;
  std::vector<int> selM, selLeaf;  // counters
  std::vector<int> curU;
  int curB, curSize, best;
  int selCnt, selIdx[LMAX];
  std::vector<Solution> sols;
  void combine();
  void dfsCombine(int lastIdx);
  void processRegion(int ri);
  bool regionNodes(const Region& r, std::vector<int>& out);

  // ---- flexibility ----
  enum { REP = 8 };  // recorded support assignments per leaf pattern
  int W;      // simulation words
  bool exh;   // simulation is exhaustive over the PIs
  std::vector<uint64_t> val, fval;    // nObj * W
  std::vector<uint64_t> val1, fval1;  // nObj (single-word resimulation)
  std::vector<uint64_t> sel, diff;
  std::vector<unsigned> affMark;
  std::vector<int> rootIdx, affDep;
  unsigned affStamp;
  uint64_t rng;
  std::set<std::pair<std::vector<int>, std::vector<int> > > printed;
  long long nSatCalls, nLines, nLocal, nSatPairs, nReachExh, nModelMismatch;
  abctime tReach, tSim, tLocal, tAim, tSat;
  uint64_t rand64() {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
  }
  void flexInit();
  void outputSolution(const Solution& s);
  void flexCore(const std::vector<int>& B, const std::vector<int>& U, uint64_t reach, uint64_t* bad);
  void forcedWord(const std::vector<int>& B, const std::vector<int>& U, const std::vector<int>& aff,
                  const std::vector<int>& drv, uint64_t* bad, bool& fresh,
                  const std::vector<int>* tgt = NULL, uint64_t* passed = NULL);
  // leaves: reachable patterns and their support
  std::vector<int> curSupp;  // PIs in the fanin cone of the current leaves
  std::vector<int> curTfi;   // AND nodes of that cone (topological order)
  std::vector<int> locIdx;
  std::vector<uint64_t> locVal;
  bool hasRep;
  uint64_t rep[64][REP];
  int repCnt[64];
  std::map<std::vector<int>, uint64_t> reachCache;
  uint64_t reachOf(const std::vector<int>& U);
  bool reachExhaustive(const std::vector<int>& U, uint64_t& reach);
  uint64_t reachUpper(const std::vector<int>& U);
  // pattern generation around SAT models
  std::vector<char> modelPi;
  std::vector<std::vector<char> > witnessPool;
  void simWord(uint64_t* out) const;
  void loadModel();
  void simNeighbors();
  void simStratified(const std::vector<int>& combos, size_t& cursor, bool fromModel);
  // three-valued reasoning (0, 1, 2 = unknown)
  std::vector<unsigned char> o3;
  std::vector<unsigned> o3Stamp, ttStamp, qStamp;
  std::vector<uint64_t> ttO, ttF;  // local truth tables: original / forced
  unsigned oStamp, fStamp;
  std::vector<int> heap;
  int O3(int x) const { return o3Stamp[x] == oStamp ? o3[x] : 2; }
  void origPropagate(const std::vector<int>& U, int u);
  bool localAllowed(const std::vector<int>& B, int c);
  // SAT.  gs_ is shared by all cuts (its learned clauses carry over); ls_ is
  // restarted for every cut and only sees the logic around it.
  SatCtx gs_, ls_;
  SatCtx* cx;  // the solver the helpers below work on
  int satKind_;
  std::vector<int> cstk, kstk, bq, bd;
  void satStart();
  int satNewVar();
  void satClause(const int* lits, int n, bool fGuard);
  void satNode(int v);
  void satCone(int r);
  void satConeBounded(const std::vector<int>& seeds, int maxDist);
  void satCopyCone(int d, int pv, std::vector<int>* seeds);
  int satDiffVar(int d, int pv, std::vector<int>* seeds);
  int satSetup(bool fShared, const std::vector<int>& B, const std::vector<int>& U, uint64_t reach,
               const std::vector<int>& aff, const uint64_t* bad, const uint64_t* allowed,
               std::vector<int>* seeds);
  void satBlock(const std::vector<int>& U, int u, int pv, int m, int c, int extraGuard);
  void spreadModel(const std::vector<int>& B, const std::vector<int>& U, uint64_t reach,
                   const std::vector<int>& aff, const std::vector<int>& drv, uint64_t* bad,
                   const uint64_t* allowed, const std::vector<int>* tgt, uint64_t* passed);
  void satComplete(const std::vector<int>& B, const std::vector<int>& U, uint64_t reach,
                   const std::vector<int>& aff, std::vector<int>& drv, uint64_t* bad,
                   uint64_t* allowed, int nOpen);
};

// ---------------------------------------------------------------------------
// Graph
// ---------------------------------------------------------------------------
void KlFlex::buildGraph(Abc_Ntk_t* pNtk) {
  nObj = Abc_NtkObjNumMax(pNtk);
  f0.assign(nObj, -1);
  f1.assign(nObj, -1);
  c0.assign(nObj, 0);
  c1.assign(nObj, 0);
  isAnd.assign(nObj, 0);
  poFan.assign(nObj, 0);
  pos.assign(nObj, -1);
  constId = -1;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachObj(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (Abc_ObjIsNode(pObj) && Abc_ObjFaninNum(pObj) == 2) {
      isAnd[id] = 1;
      f0[id] = Abc_ObjFaninId0(pObj);
      f1[id] = Abc_ObjFaninId1(pObj);
      c0[id] = (char)Abc_ObjFaninC0(pObj);
      c1[id] = (char)Abc_ObjFaninC1(pObj);
    } else if (pObj->Type == ABC_OBJ_CONST1) {
      constId = id;
    }
  }
  Abc_NtkForEachCi(pNtk, pObj, i) pis.push_back(Abc_ObjId(pObj));
  Abc_NtkForEachCo(pNtk, pObj, i) poFan[Abc_ObjFaninId0(pObj)] = 1;

  // AND fanouts
  foBeg.assign(nObj + 1, 0);
  for (int v = 0; v < nObj; ++v) {
    if (!isAnd[v]) continue;
    ++foBeg[f0[v] + 1];
    if (f1[v] != f0[v]) ++foBeg[f1[v] + 1];
  }
  for (int v = 0; v < nObj; ++v) foBeg[v + 1] += foBeg[v];
  foAdj.assign(foBeg[nObj], 0);
  {
    std::vector<int> fill(foBeg.begin(), foBeg.end() - 1);
    for (int v = 0; v < nObj; ++v) {
      if (!isAnd[v]) continue;
      foAdj[fill[f0[v]]++] = v;
      if (f1[v] != f0[v]) foAdj[fill[f1[v]]++] = v;
    }
  }

  // topological order of the AND nodes (iterative DFS)
  std::vector<char> state(nObj, 0);
  std::vector<int> st;
  for (int r = 0; r < nObj; ++r) {
    if (!isAnd[r] || state[r]) continue;
    st.push_back(r);
    while (!st.empty()) {
      int v = st.back();
      if (state[v] == 2) {
        st.pop_back();
        continue;
      }
      if (state[v] == 0) {
        state[v] = 1;
        int a = f0[v], b = f1[v];
        if (isAnd[a] && !state[a]) st.push_back(a);
        if (isAnd[b] && !state[b]) st.push_back(b);
      } else {
        state[v] = 2;
        pos[v] = (int)order.size();
        order.push_back(v);
        st.pop_back();
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Step 1: irredundant k-feasible cuts of every AND node (trivial cut excluded)
// ---------------------------------------------------------------------------
bool KlFlex::mergeCuts(const Cut& a, const Cut& b, Cut& out) const {
  int i = 0, j = 0, n = 0;
  while (i < a.n && j < b.n) {
    if (n == K) return false;
    if (a.leaf[i] < b.leaf[j])
      out.leaf[n++] = a.leaf[i++];
    else if (a.leaf[i] > b.leaf[j])
      out.leaf[n++] = b.leaf[j++];
    else {
      out.leaf[n++] = a.leaf[i++];
      ++j;
    }
  }
  while (i < a.n) {
    if (n == K) return false;
    out.leaf[n++] = a.leaf[i++];
  }
  while (j < b.n) {
    if (n == K) return false;
    out.leaf[n++] = b.leaf[j++];
  }
  out.n = n;
  out.sig = a.sig | b.sig;
  return true;
}

void KlFlex::enumCuts() {
  cb.assign(nObj, 0);
  ce.assign(nObj, 0);
  std::vector<Cut> cand;
  Cut ta, tb, c;
  ta.n = tb.n = 1;
  for (size_t oi = 0; oi < order.size(); ++oi) {
    int v = order[oi];
    int a = f0[v], b = f1[v];
    ta.leaf[0] = a;
    ta.sig = 1ULL << (a & 63);
    tb.leaf[0] = b;
    tb.sig = 1ULL << (b & 63);
    int na = 1 + ce[a] - cb[a], nb = 1 + ce[b] - cb[b];
    cand.clear();
    for (int i = 0; i < na; ++i) {
      const Cut& A = i ? pool[cb[a] + i - 1] : ta;
      for (int j = 0; j < nb; ++j) {
        const Cut& B = j ? pool[cb[b] + j - 1] : tb;
        if (popcount64(A.sig | B.sig) > K) continue;
        if (!mergeCuts(A, B, c)) continue;
        cand.push_back(c);
      }
    }
    // keep the inclusion-minimal cuts (also removes duplicates)
    int beg = (int)pool.size();
    for (int n = 1; n <= K; ++n) {
      for (size_t t = 0; t < cand.size(); ++t) {
        const Cut& x = cand[t];
        if (x.n != n) continue;
        bool dom = false;
        for (int q = beg; q < (int)pool.size() && !dom; ++q) {
          const Cut& y = pool[q];
          if (y.sig & ~x.sig) continue;
          dom = std::includes(x.leaf, x.leaf + x.n, y.leaf, y.leaf + y.n);
        }
        if (!dom) pool.push_back(x);
      }
    }
    cb[v] = beg;
    ce[v] = (int)pool.size();
  }
}

// ---------------------------------------------------------------------------
// (K3): no leaf is redundant.  Leaf u is redundant iff the other leaves block
// every path from u to the PIs, i.e. iff some non-trivial irredundant cut of
// u is contained in U \ {u}.
// ---------------------------------------------------------------------------
bool KlFlex::k3ok(const int* U, int n) {
  ++k3Stamp;
  uint64_t usig = 0;
  for (int i = 0; i < n; ++i) {
    k3Mark[U[i]] = k3Stamp;
    usig |= 1ULL << (U[i] & 63);
  }
  for (int i = 0; i < n; ++i) {
    int u = U[i];
    for (int ci = cb[u]; ci < ce[u]; ++ci) {
      const Cut& C = pool[ci];
      if (C.n >= n || (C.sig & ~usig)) continue;
      bool all = true;
      for (int t = 0; t < C.n && all; ++t) all = (k3Mark[C.leaf[t]] == k3Stamp);
      if (all) return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Step 2: connected regions
//
// State: tops (roots without fanout inside the region), leaves U and the node
// set M = nodes reachable from the tops when stopping at U.  The first top
// (seed) is the top-most one in topological order.  A node of M that has a
// fanout y outside M is visible unless y is added to M later, which requires
// a new top whose cone contains y.  The search picks one such y and either
// covers it (trying every possible smallest top that covers it) or bans it.
// Every connected region is generated exactly once.
// ---------------------------------------------------------------------------

// Traverse the cone of p w.r.t. cut C under the current state.  Fails when
// the cone is inconsistent with the state (it runs into a leaf of U that is
// not in C, contains a banned node or an existing top) or does not contain y.
// On success coneBuf holds the cone and coneTopOk tells whether p may be
// used as a new top under the canonical-order rule.
bool KlFlex::coneCheck(int p, const Cut& C, int y) {
  ++cutStamp;
  for (int i = 0; i < C.n; ++i) cutMark[C.leaf[i]] = cutStamp;
  ++visStamp;
  stk.clear();
  coneBuf.clear();
  stk.push_back(p);
  vis[p] = visStamp;
  bool hasY = false;
  while (!stk.empty()) {
    int x = stk.back();
    stk.pop_back();
    if (banned[x] || isTop[x]) return false;
    coneBuf.push_back(x);
    if (x == y) hasY = true;
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[x] : f0[x];
      if (cutMark[ch] == cutStamp) continue;
      if (isLeaf[ch] || !isAnd[ch]) return false;
      if (vis[ch] != visStamp) {
        vis[ch] = visStamp;
        stk.push_back(ch);
      }
    }
  }
  if (!hasY) return false;
  coneTopOk = true;
  for (size_t i = 0; i < coverDec.size() && coneTopOk; ++i)
    if (pos[p] < pos[coverDec[i].second] && vis[coverDec[i].first] == visStamp)
      coneTopOk = false;
  return true;
}

// All (top, cut) pairs whose cone contains the escaping node y.
void KlFlex::genCandidates(int y, std::vector<std::pair<int, int> >& out) {
  std::vector<int>& queue = candQueue;
  queue.clear();
  ++bfsStamp;
  queue.push_back(y);
  bfsMark[y] = bfsStamp;
  int room = K - (int)Ulist.size();
  for (size_t h = 0; h < queue.size(); ++h) {
    int p = queue[h];
    bool pass = false;
    for (int ci = cb[p]; ci < ce[p]; ++ci) {
      const Cut& C = pool[ci];
      int nNew = 0;
      bool bad = false;
      for (int i = 0; i < C.n && !bad; ++i) {
        int u = C.leaf[i];
        if (isLeaf[u]) continue;
        if (inM[u] || ++nNew > room) bad = true;
      }
      if (bad) continue;
      if (!coneCheck(p, C, y)) continue;
      pass = true;
      if (coneTopOk) out.push_back(std::make_pair(p, ci));
    }
    if (!pass) continue;
    for (int e = foBeg[p]; e < foBeg[p + 1]; ++e) {
      int f = foAdj[e];
      if (bfsMark[f] == bfsStamp) continue;
      bfsMark[f] = bfsStamp;
      if (inM[f] || isLeaf[f] || banned[f] || pos[f] >= seedPos) continue;
      queue.push_back(f);
    }
  }
}

void KlFlex::record(int forced) {
  int size = (int)Mst.size();
  // a region with b visible nodes can be completed by other regions with at
  // most (L - b) * coneMax nodes in total; skip it if that cannot reach the
  // best size known
  bool useful = (long long)size + (long long)(L - forced) * coneMax >= lbBest;
  if (size > lbBest) lbBest = size;
  if (!fStore || !useful) return;
  Region r;
  r.size = (int)Mst.size();
  r.b = (unsigned char)forced;
  r.n = (unsigned char)Ulist.size();
  r.nt = (unsigned char)tops.size();
  for (int i = 0; i < KMAX; ++i) r.leaf[i] = i < r.n ? Ulist[i] : -1;
  std::sort(r.leaf, r.leaf + r.n);
  for (int i = 0; i < LMAX; ++i) r.top[i] = i < r.nt ? tops[i] : -1;
  regs.push_back(r);
}

void KlFlex::explore() {
  ++nStates;
  int forced = (int)tops.size();
  int soft = 0;  // nodes that become visible unless all their escapes get covered
  int y = -1;
  for (size_t i = 0; i < Mst.size(); ++i) {
    int x = Mst[i];
    if (isTop[x]) continue;
    bool hard = poFan[x] != 0, pend = false;
    for (int e = foBeg[x]; e < foBeg[x + 1]; ++e) {
      int z = foAdj[e];
      if (inM[z]) continue;
      if (isLeaf[z] || banned[z] || pos[z] > seedPos) {
        hard = true;
      } else {
        pend = true;
        if (y < 0 || pos[z] < pos[y]) y = z;
      }
    }
    if (hard)
      ++forced;
    else if (pend)
      ++soft;
  }
  if (forced > Lcur) return;
  // Bound: every further top adds at most coneMax nodes and one visible
  // node, and so does every other region of a union.  (L is used on purpose:
  // the bound is about unions of the final problem.)
  int size = (int)Mst.size();
  if ((long long)size + (long long)(L - forced) * coneMax < lbBest) return;
  if (y < 0) {
    record(forced);
    return;
  }
  if (forced == Lcur) {  // no room for another top: every pending escape stays
    if (soft == 0) record(forced);
    return;
  }
  std::vector<std::pair<int, int> > cands;
  genCandidates(y, cands);
  for (size_t c = 0; c < cands.size(); ++c) {
    int p = cands[c].first;
    const Cut& C = pool[cands[c].second];
    coneCheck(p, C, y);  // refill coneBuf
    int gain = 0;
    for (size_t i = 0; i < coneBuf.size(); ++i) gain += !inM[coneBuf[i]];
    if ((long long)size + gain + (long long)(L - forced - 1) * coneMax < lbBest) continue;
    size_t m0 = Mst.size(), u0 = Ulist.size();
    for (int i = 0; i < C.n; ++i) {
      int u = C.leaf[i];
      if (!isLeaf[u]) {
        isLeaf[u] = 1;
        Ulist.push_back(u);
      }
    }
    for (size_t i = 0; i < coneBuf.size(); ++i) {
      int x = coneBuf[i];
      if (!inM[x]) {
        inM[x] = 1;
        Mst.push_back(x);
      }
    }
    tops.push_back(p);
    isTop[p] = 1;
    coverDec.push_back(std::make_pair(y, p));
    if (Ulist.size() == u0 || k3ok(&Ulist[0], (int)Ulist.size())) explore();
    coverDec.pop_back();
    isTop[p] = 0;
    tops.pop_back();
    while (Mst.size() > m0) {
      inM[Mst.back()] = 0;
      Mst.pop_back();
    }
    while (Ulist.size() > u0) {
      isLeaf[Ulist.back()] = 0;
      Ulist.pop_back();
    }
  }
  banned[y] = 1;
  explore();
  banned[y] = 0;
}

void KlFlex::enumRegions(int lp, bool store) {
  Lcur = lp;
  fStore = store;
  for (size_t oi = 0; oi < order.size(); ++oi) {
    int v = order[oi];
    seedPos = pos[v];
    for (int ci = cb[v]; ci < ce[v]; ++ci) {
      const Cut& C = pool[ci];
      for (int i = 0; i < C.n; ++i) {
        isLeaf[C.leaf[i]] = 1;
        Ulist.push_back(C.leaf[i]);
      }
      stk.clear();
      stk.push_back(v);
      inM[v] = 1;
      Mst.push_back(v);
      while (!stk.empty()) {
        int x = stk.back();
        stk.pop_back();
        for (int e = 0; e < 2; ++e) {
          int ch = e ? f1[x] : f0[x];
          if (isLeaf[ch] || inM[ch]) continue;
          inM[ch] = 1;
          Mst.push_back(ch);
          stk.push_back(ch);
        }
      }
      tops.push_back(v);
      isTop[v] = 1;
      explore();
      isTop[v] = 0;
      tops.clear();
      for (size_t i = 0; i < Mst.size(); ++i) inM[Mst[i]] = 0;
      Mst.clear();
      for (size_t i = 0; i < Ulist.size(); ++i) isLeaf[Ulist[i]] = 0;
      Ulist.clear();
    }
  }
}

// ---------------------------------------------------------------------------
// Step 3: best unions of connected regions (branch and bound)
//
// Regions are sorted by decreasing size and a union is built in increasing
// index order, so after picking region r with rr roots left, at most rr more
// regions of size <= size(r) can follow.
// ---------------------------------------------------------------------------
static bool regionLess(const Region& a, const Region& b) { return a.size > b.size; }

// Nodes of region r; false if it collides with the current selection.
bool KlFlex::regionNodes(const Region& r, std::vector<int>& out) {
  ++cutStamp;
  for (int i = 0; i < r.n; ++i) {
    if (selM[r.leaf[i]]) return false;  // leaf inside a selected region
    cutMark[r.leaf[i]] = cutStamp;
  }
  ++visStamp;
  stk.clear();
  out.clear();
  for (int i = 0; i < r.nt; ++i) {
    if (vis[r.top[i]] == visStamp) continue;
    vis[r.top[i]] = visStamp;
    stk.push_back(r.top[i]);
  }
  while (!stk.empty()) {
    int x = stk.back();
    stk.pop_back();
    if (selM[x] || selLeaf[x]) return false;  // overlap / adjacency
    out.push_back(x);
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[x] : f0[x];
      if (cutMark[ch] == cutStamp || vis[ch] == visStamp) continue;
      vis[ch] = visStamp;
      stk.push_back(ch);
    }
  }
  return true;
}

void KlFlex::processRegion(int ri) {
  const Region& r = regs[ri];
  if (curB + r.b > L) return;
  int nNew = 0;
  for (int i = 0; i < r.n; ++i)
    if (!selLeaf[r.leaf[i]]) ++nNew;
  if ((int)curU.size() + nNew > K) return;
  std::vector<int> nodes;
  if (selCnt > 0) {
    if (!regionNodes(r, nodes)) return;
  } else {
    regionNodes(r, nodes);
  }
  size_t u0 = curU.size();
  for (int i = 0; i < r.n; ++i)
    if (!selLeaf[r.leaf[i]]) curU.push_back(r.leaf[i]);
  bool ok = (selCnt == 0 || nNew == 0 || k3ok(&curU[0], (int)curU.size()));
  if (ok) {
    for (int i = 0; i < r.n; ++i) ++selLeaf[r.leaf[i]];
    for (size_t i = 0; i < nodes.size(); ++i) selM[nodes[i]] = 1;
    curB += r.b;
    curSize += r.size;
    selIdx[selCnt++] = ri;
    if (curSize > best) {
      best = curSize;
      sols.clear();
    }
    if (curSize == best) {
      Solution s;
      s.cnt = selCnt;
      for (int i = 0; i < LMAX; ++i) s.idx[i] = i < selCnt ? selIdx[i] : -1;
      sols.push_back(s);
    }
    dfsCombine(ri);
    --selCnt;
    curSize -= r.size;
    curB -= r.b;
    for (size_t i = 0; i < nodes.size(); ++i) selM[nodes[i]] = 0;
    for (int i = 0; i < r.n; ++i) --selLeaf[r.leaf[i]];
  }
  curU.resize(u0);
}

void KlFlex::dfsCombine(int lastIdx) {
  int rr = L - curB;
  if (rr <= 0) return;
  int nR = (int)regs.size();
  if (selCnt == 0) {
    for (int i = 0; i < nR; ++i) {
      if ((long long)regs[i].size * rr < best) break;
      processRegion(i);
    }
    return;
  }
  // (a) regions sharing a leaf with the current selection
  size_t nu = curU.size();
  for (size_t j = 0; j < nu; ++j) {
    int u = curU[j];
    const int* lb = &lfAdj[0] + lfBeg[u];
    const int* le = &lfAdj[0] + lfBeg[u + 1];
    for (const int* it = std::upper_bound(lb, le, lastIdx); it != le; ++it) {
      const Region& r = regs[*it];
      if (curSize + (long long)r.size * rr < best) break;
      bool earlier = false;
      for (int t = 0; t < r.n && !earlier; ++t)
        for (size_t q = 0; q < j && !earlier; ++q) earlier = (r.leaf[t] == curU[q]);
      if (earlier) continue;  // handled through an earlier shared leaf
      processRegion(*it);
    }
  }
  // (b) regions with leaves disjoint from the current selection
  int room = K - (int)nu;
  for (int n = 2; n <= room; ++n) {
    const std::vector<int>& lst = byN[n];
    for (std::vector<int>::const_iterator it =
             std::upper_bound(lst.begin(), lst.end(), lastIdx);
         it != lst.end(); ++it) {
      const Region& r = regs[*it];
      if (curSize + (long long)r.size * rr < best) break;
      bool share = false;
      for (int t = 0; t < r.n && !share; ++t) share = selLeaf[r.leaf[t]] != 0;
      if (share) continue;
      processRegion(*it);
    }
  }
}

void KlFlex::combine() {
  std::stable_sort(regs.begin(), regs.end(), regionLess);
  int nR = (int)regs.size();
  lfBeg.assign(nObj + 1, 0);
  for (int i = 0; i < nR; ++i)
    for (int t = 0; t < regs[i].n; ++t) ++lfBeg[regs[i].leaf[t] + 1];
  for (int v = 0; v < nObj; ++v) lfBeg[v + 1] += lfBeg[v];
  lfAdj.assign(lfBeg[nObj], 0);
  {
    std::vector<int> fill(lfBeg.begin(), lfBeg.end() - 1);
    for (int i = 0; i < nR; ++i) {
      byN[regs[i].n].push_back(i);
      for (int t = 0; t < regs[i].n; ++t) lfAdj[fill[regs[i].leaf[t]]++] = i;
    }
  }
  selM.assign(nObj, 0);
  selLeaf.assign(nObj, 0);
  curB = curSize = best = 0;
  selCnt = 0;
  dfsCombine(-1);
}

// ---------------------------------------------------------------------------
// Step 4: flexibility
// ---------------------------------------------------------------------------
void KlFlex::flexInit() {
  int nPi = (int)pis.size();
  exh = false;
  W = 32;
  if (!fNoExh_ && nPi <= 16) {
    long long w = nPi <= 6 ? 1 : (1LL << (nPi - 6));
    if (w * nObj <= (1LL << 22)) {
      exh = true;
      W = (int)w;
    }
  }
  rng = 0x9E3779B97F4A7C15ULL;
  val.assign((size_t)nObj * W, 0);
  fval.assign((size_t)nObj * W, 0);
  val1.assign(nObj, 0);
  fval1.assign(nObj, 0);
  diff.assign(W, 0);
  affMark.assign(nObj, 0);
  rootIdx.assign(nObj, 0);
  affDep.assign(nObj, 0);
  affStamp = 0;
  nSatCalls = nLines = nLocal = nSatPairs = nReachExh = nModelMismatch = 0;
  tReach = tSim = tLocal = tAim = tSat = 0;
  locIdx.assign(nObj, 0);
  gs_.init(nObj);
  ls_.init(nObj);
  cx = &gs_;
  hasRep = false;
  o3.assign(nObj, 2);
  o3Stamp.assign(nObj, 0);
  ttStamp.assign(nObj, 0);
  ttO.assign(nObj, 0);
  ttF.assign(nObj, 0);
  qStamp.assign(nObj, 0);
  oStamp = fStamp = 0;
  static const uint64_t kProj[6] = {
      0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
      0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  for (int i = 0; i < nPi; ++i) {
    uint64_t* p = &val[(size_t)pis[i] * W];
    for (int w = 0; w < W; ++w) {
      if (!exh)
        p[w] = rand64();
      else if (i < 6)
        p[w] = kProj[i];
      else
        p[w] = ((w >> (i - 6)) & 1) ? ~0ULL : 0ULL;
    }
  }
  if (constId >= 0)
    for (int w = 0; w < W; ++w) val[(size_t)constId * W + w] = ~0ULL;
  for (size_t oi = 0; oi < order.size(); ++oi) {
    int v = order[oi];
    const uint64_t* a = &val[(size_t)f0[v] * W];
    const uint64_t* b = &val[(size_t)f1[v] * W];
    uint64_t ma = c0[v] ? ~0ULL : 0ULL, mb = c1[v] ? ~0ULL : 0ULL;
    uint64_t* o = &val[(size_t)v * W];
    for (int w = 0; w < W; ++w) o[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
}

void KlFlex::satClause(const int* lits, int n, bool fGuard) {
  int buf[84];
  std::vector<int> big;
  int* p = buf;
  if (n > 80) {
    big.resize(n + 1);
    p = &big[0];
  }
  int k = 0;
  if (fGuard && cx->guard >= 0) p[k++] = cx->guard;
  for (int i = 0; i < n; ++i) p[k++] = lits[i];
  cx->sat.addClause(p, k);
}

int KlFlex::satNewVar() {
  cx->nVars = cx->sat.firstFreeVar(cx->nVars);
  int v = cx->nVars++;
  cx->sat.setNVars(cx->nVars);
  return v;
}

// Start an empty solver in the current context.  Variable v < nObj stands
// for node v; the clauses of a node are added on demand, so the solver only
// ever sees the logic that the questions are about.
void KlFlex::satStart() {
  cx->sat.create(satKind_);
  cx->nVars = nObj;
  cx->sat.setNVars(cx->nVars);
  ++cx->netStamp;
  ++cx->cutStamp;
  cx->live = true;
  cx->actVar = cx->guard = -1;
  if (constId >= 0) {
    int c = Abc_Var2Lit(constId, 0);
    satClause(&c, 1, false);
  }
}

// Clauses of one AND node of the original network (once per solver).
void KlFlex::satNode(int v) {
  if (cx->cnfMark[v] == cx->netStamp) return;
  cx->cnfMark[v] = cx->netStamp;
  int c[3];
  int la = Abc_Var2Lit(f0[v], c0[v]), lb = Abc_Var2Lit(f1[v], c1[v]);
  c[0] = Abc_Var2Lit(v, 1), c[1] = la;
  satClause(c, 2, false);
  c[1] = lb;
  satClause(c, 2, false);
  c[0] = Abc_Var2Lit(v, 0), c[1] = Abc_LitNot(la), c[2] = Abc_LitNot(lb);
  satClause(c, 3, false);
}

// Add the clauses of the whole fanin cone of node r of the original network.
void KlFlex::satCone(int r) {
  if (!isAnd[r] || cx->cnfFull[r] == cx->netStamp) return;
  cx->cnfFull[r] = cx->netStamp;
  cstk.clear();
  cstk.push_back(r);
  while (!cstk.empty()) {
    int v = cstk.back();
    cstk.pop_back();
    satNode(v);
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[v] : f0[v];
      if (!isAnd[ch] || cx->cnfFull[ch] == cx->netStamp) continue;
      cx->cnfFull[ch] = cx->netStamp;
      cstk.push_back(ch);
    }
  }
}

// Add the clauses of the nodes within distance maxDist of the seeds only.
// The signals below stay unconstrained, which over-approximates the network:
// whatever is unsatisfiable with this part is unsatisfiable with all of it.
void KlFlex::satConeBounded(const std::vector<int>& seeds, int maxDist) {
  ++bfsStamp;
  bq.clear();
  bd.clear();
  for (size_t i = 0; i < seeds.size(); ++i) {
    int v = seeds[i];
    if (!isAnd[v] || bfsMark[v] == bfsStamp) continue;
    bfsMark[v] = bfsStamp;
    bq.push_back(v);
    bd.push_back(0);
  }
  for (size_t h = 0; h < bq.size(); ++h) {
    int v = bq[h], d = bd[h];
    satNode(v);
    if (d == maxDist) continue;
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[v] : f0[v];
      if (!isAnd[ch] || bfsMark[ch] == bfsStamp) continue;
      bfsMark[ch] = bfsStamp;
      bq.push_back(ch);
      bd.push_back(d + 1);
    }
  }
}

// Add the clauses of the forced copy of the affected node d and of the part
// of its fanin cone that is affected as well; pv is the variable of root 0.
// The original cones of the signals feeding the copy are loaded as well, or,
// if seeds is given, only recorded there.
void KlFlex::satCopyCone(int d, int pv, std::vector<int>* seeds) {
  if (cx->cpyMark[d] == cx->cutStamp) return;
  cx->cpyMark[d] = cx->cutStamp;
  kstk.clear();
  kstk.push_back(d);
  int c[3];
  while (!kstk.empty()) {
    int v = kstk.back();
    kstk.pop_back();
    if (seeds) seeds->push_back(v);
    int var[2];
    for (int e = 0; e < 2; ++e) {
      int t = e ? f1[v] : f0[v];
      if (affMark[t] != affStamp) {
        if (seeds)
          seeds->push_back(t);
        else
          satCone(t);
        var[e] = t;
      } else if (rootIdx[t] >= 0) {
        var[e] = pv + rootIdx[t];
      } else {
        var[e] = cx->copyVar[t];
        if (cx->cpyMark[t] != cx->cutStamp) {
          cx->cpyMark[t] = cx->cutStamp;
          kstk.push_back(t);
        }
      }
    }
    int la = Abc_Var2Lit(var[0], c0[v]), lb = Abc_Var2Lit(var[1], c1[v]);
    int o = cx->copyVar[v];
    c[0] = Abc_Var2Lit(o, 1), c[1] = la;
    satClause(c, 2, true);
    c[1] = lb;
    satClause(c, 2, true);
    c[0] = Abc_Var2Lit(o, 0), c[1] = Abc_LitNot(la), c[2] = Abc_LitNot(lb);
    satClause(c, 3, true);
  }
}

// Simulate one 64-bit word of the whole network; PI words are in out[pi].
void KlFlex::simWord(uint64_t* out) const {
  if (constId >= 0) out[constId] = ~0ULL;
  for (size_t oi = 0; oi < order.size(); ++oi) {
    int v = order[oi];
    out[v] = (out[f0[v]] ^ (c0[v] ? ~0ULL : 0ULL)) & (out[f1[v]] ^ (c1[v] ? ~0ULL : 0ULL));
  }
}

// Remember the PI assignment of the last SAT model (also in the pool of
// recent witnesses, which is replayed for later regions).
void KlFlex::loadModel() {
  modelPi.resize(pis.size());
  for (size_t i = 0; i < pis.size(); ++i) modelPi[i] = (char)cx->sat.value(pis[i]);
  if (witnessPool.size() < 8)
    witnessPool.push_back(modelPi);
  else
    witnessPool[rand64() % witnessPool.size()] = modelPi;
}

// Simulate 64 patterns around modelPi (bit 0 is modelPi itself): every other
// bit flips a few PIs that feed the current leaves (plus, for some patterns,
// one arbitrary PI).  This changes the leaf pattern while keeping the rest of
// the network, and hence most observability conditions, as they are.
void KlFlex::simNeighbors() {
  int ns = (int)curSupp.size();
  for (size_t i = 0; i < pis.size(); ++i) val1[pis[i]] = modelPi[i] ? ~0ULL : 0ULL;
  for (int bit = 1; bit < 64; ++bit) {
    int nf = 1 + (int)(rand64() % 3);
    for (int t = 0; t < nf && ns > 0; ++t) val1[curSupp[rand64() % ns]] ^= 1ULL << bit;
    if (bit >= 48) val1[pis[rand64() % pis.size()]] ^= 1ULL << bit;
  }
  simWord(&val1[0]);
}

// Simulate 64 patterns whose leaf patterns are chosen: bit b uses the
// (cursor + b)-th entry of combos, i.e. a leaf pattern u together with one of
// the recorded assignments of the leaf support that produce u.  The PIs
// outside the support are taken from modelPi (fromModel) or are random.
void KlFlex::simStratified(const std::vector<int>& combos, size_t& cursor, bool fromModel) {
  int ns = (int)curSupp.size();
  for (size_t i = 0; i < pis.size(); ++i)
    val1[pis[i]] = fromModel ? (modelPi[i] ? ~0ULL : 0ULL) : rand64();
  for (int bit = 0; bit < 64; ++bit) {
    if (fromModel && cursor == 0 && bit == 0) continue;  // the model itself
    int code = combos[(cursor + bit) % combos.size()];
    uint64_t idx = rep[code >> 4][code & 15];
    for (int i = 0; i < ns; ++i) {
      uint64_t& w = val1[curSupp[i]];
      w = (w & ~(1ULL << bit)) | (((idx >> i) & 1ULL) << bit);
    }
  }
  cursor += 64;
  simWord(&val1[0]);
}

// Exact set of reachable leaf patterns by exhaustive simulation of the fanin
// cone of the leaves over the PIs of that cone (false if that is too much
// work).  Also records, for every reachable pattern, a few assignments of
// those PIs that produce it (rep).
bool KlFlex::reachExhaustive(const std::vector<int>& U, uint64_t& reach) {
  int ns = (int)curSupp.size(), n = (int)U.size();
  if (ns > 30) return false;
  long long wl = ns <= 6 ? 1 : (1LL << (ns - 6));
  long long nLoc = (long long)ns + (long long)curTfi.size();
  if (wl * (nLoc + (4LL << n)) > (1LL << 26)) return false;
  static const uint64_t kProj[6] = {
      0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
      0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  int blk = (int)std::min(wl, 256LL);
  locVal.resize((size_t)nLoc * blk);
  for (int i = 0; i < ns; ++i) locIdx[curSupp[i]] = i;
  for (size_t t = 0; t < curTfi.size(); ++t) locIdx[curTfi[t]] = ns + (int)t;
  const uint64_t* lv[KMAX];
  for (int i = 0; i < n; ++i) lv[i] = &locVal[(size_t)locIdx[U[i]] * blk];
  uint64_t seen[64];
  memset(seen, 0, sizeof(seen));
  memset(repCnt, 0, sizeof(repCnt));
  reach = 0;
  uint64_t valid = ns >= 6 ? ~0ULL : ((1ULL << (1 << ns)) - 1);  // patterns per word
  int nPat = 1 << n;
  uint64_t mt[64];
  for (long long w0 = 0; w0 < wl; w0 += blk) {
    for (int i = 0; i < ns; ++i) {
      uint64_t* p = &locVal[(size_t)i * blk];
      for (int w = 0; w < blk; ++w)
        p[w] = i < 6 ? kProj[i] : ((((w0 + w) >> (i - 6)) & 1) ? ~0ULL : 0ULL);
    }
    for (size_t t = 0; t < curTfi.size(); ++t) {
      int v = curTfi[t];
      const uint64_t* a = &locVal[(size_t)locIdx[f0[v]] * blk];
      const uint64_t* b = &locVal[(size_t)locIdx[f1[v]] * blk];
      uint64_t ma = c0[v] ? ~0ULL : 0ULL, mb = c1[v] ? ~0ULL : 0ULL;
      uint64_t* o = &locVal[(size_t)(ns + t) * blk];
      for (int w = 0; w < blk; ++w) o[w] = (a[w] ^ ma) & (b[w] ^ mb);
    }
    for (int w = 0; w < blk; ++w) {
      // mt[u] = patterns of this word under which the leaves show u
      mt[0] = valid;
      for (int i = 0; i < n; ++i) {
        uint64_t x = lv[i][w];
        for (int j = (1 << i) - 1; j >= 0; --j) {
          uint64_t t = mt[j];
          mt[2 * j + 1] = t & x;
          mt[2 * j] = t & ~x;
        }
      }
      for (int uu = 0; uu < nPat; ++uu) {
        if (!mt[uu]) continue;
        reach |= 1ULL << uu;
        // remember a few assignments producing uu (reservoir over the words)
        uint64_t cnt = ++seen[uu];
        int slot = -1;
        if (cnt <= (uint64_t)REP) {
          slot = repCnt[uu]++;
        } else {
          uint64_t r = rand64();
          if (cnt < (1ULL << 32) && (((r & 0xFFFFFFFFULL) * cnt) >> 32) < (uint64_t)REP) slot = (int)((r >> 40) % REP);
        }
        if (slot < 0) continue;
        // a random set bit of mt[uu]
        uint64_t x = mt[uu];
        for (int skip = (int)(rand64() % popcount64(x)); skip > 0; --skip) x &= x - 1;
        rep[uu][slot] = (uint64_t)(w0 + w) * 64 + __builtin_ctzll(x);
      }
    }
  }
  hasRep = true;
  return true;
}

// Upper bound of the reachable leaf patterns: grow a window from the leaves
// towards the PIs while it has at most 16 inputs (always expanding the input
// that adds the fewest new inputs), then enumerate all input assignments of
// the window.  A pattern that the window cannot produce is unreachable.
uint64_t KlFlex::reachUpper(const std::vector<int>& U) {
  const int LIM = 16;
  int n = (int)U.size();
  ++visStamp;  // vis == visStamp: in the window (expanded) or a window input
  std::vector<int> front, region;
  for (int i = 0; i < n; ++i) {
    vis[U[i]] = visStamp;
    front.push_back(U[i]);
  }
  while (region.size() < 3000) {
    int bestI = -1, bestCost = 3;
    for (size_t i = 0; i < front.size(); ++i) {
      int x = front[i];
      if (!isAnd[x]) continue;
      int cost = (vis[f0[x]] != visStamp) + (vis[f1[x]] != visStamp) - 1;
      if (cost < bestCost || (cost == bestCost && pos[x] > pos[front[bestI]])) bestCost = cost, bestI = (int)i;
    }
    if (bestI < 0 || (int)front.size() + bestCost > LIM) break;
    int x = front[bestI];
    front[bestI] = front.back();
    front.pop_back();
    region.push_back(x);
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[x] : f0[x];
      if (vis[ch] == visStamp) continue;
      vis[ch] = visStamp;
      front.push_back(ch);
    }
  }
  std::sort(region.begin(), region.end(), LessByPos(pos));
  static const uint64_t kProj[6] = {
      0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
      0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  int ns = (int)front.size();
  int wl = ns <= 6 ? 1 : (1 << (ns - 6));
  locVal.resize((size_t)(ns + region.size()) * wl);
  for (int i = 0; i < ns; ++i) {
    locIdx[front[i]] = i;
    uint64_t* p = &locVal[(size_t)i * wl];
    for (int w = 0; w < wl; ++w) p[w] = i < 6 ? kProj[i] : (((w >> (i - 6)) & 1) ? ~0ULL : 0ULL);
  }
  for (size_t t = 0; t < region.size(); ++t) {
    int v = region[t];
    locIdx[v] = ns + (int)t;
    const uint64_t* a = &locVal[(size_t)locIdx[f0[v]] * wl];
    const uint64_t* b = &locVal[(size_t)locIdx[f1[v]] * wl];
    uint64_t ma = c0[v] ? ~0ULL : 0ULL, mb = c1[v] ? ~0ULL : 0ULL;
    uint64_t* o = &locVal[(size_t)(ns + t) * wl];
    for (int w = 0; w < wl; ++w) o[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
  const uint64_t* lv[KMAX];
  for (int i = 0; i < n; ++i) lv[i] = &locVal[(size_t)locIdx[U[i]] * wl];
  uint64_t all = (n == 6) ? ~0ULL : ((1ULL << (1 << n)) - 1);
  uint64_t up = 0;
  int nBits = ns >= 6 ? 64 : (1 << ns);
  for (int w = 0; w < wl && up != all; ++w)
    for (int bit = 0; bit < nBits; ++bit) {
      int uu = 0;
      for (int i = 0; i < n; ++i) uu = (uu << 1) | (int)((lv[i][w] >> bit) & 1);
      up |= 1ULL << uu;
    }
  return up;
}

// Set of leaf patterns that some PI assignment produces (bit u of the mask).
// Also prepares sel[], curSupp, curTfi and (when possible) rep[] for U.
uint64_t KlFlex::reachOf(const std::vector<int>& U) {
  int n = (int)U.size();
  int nPat = 1 << n;
  // sel[u] = simulation patterns under which the leaves show the value u
  sel.assign((size_t)nPat * W, 0);
  for (int w = 0; w < W; ++w) sel[w] = ~0ULL;
  for (int i = 0; i < n; ++i) {
    const uint64_t* lv = &val[(size_t)U[i] * W];
    for (int j = (1 << i) - 1; j >= 0; --j) {
      uint64_t* src = &sel[(size_t)j * W];
      uint64_t* d1 = &sel[(size_t)(2 * j + 1) * W];
      uint64_t* d0 = &sel[(size_t)(2 * j) * W];
      for (int w = 0; w < W; ++w) {
        uint64_t s = src[w];
        d1[w] = s & lv[w];
        d0[w] = s & ~lv[w];
      }
    }
  }
  uint64_t reach = 0;
  for (int u = 0; u < nPat; ++u) {
    const uint64_t* s = &sel[(size_t)u * W];
    for (int w = 0; w < W; ++w)
      if (s[w]) {
        reach |= 1ULL << u;
        break;
      }
  }
  hasRep = false;
  if (exh) return reach;

  // fanin cone of the leaves and the PIs feeding it
  curSupp.clear();
  curTfi.clear();
  ++visStamp;
  stk.clear();
  for (int i = 0; i < n; ++i) {
    vis[U[i]] = visStamp;
    stk.push_back(U[i]);
  }
  while (!stk.empty()) {
    int x = stk.back();
    stk.pop_back();
    if (!isAnd[x]) {
      if (x != constId) curSupp.push_back(x);
      continue;
    }
    curTfi.push_back(x);
    for (int e = 0; e < 2; ++e) {
      int ch = e ? f1[x] : f0[x];
      if (vis[ch] == visStamp) continue;
      vis[ch] = visStamp;
      stk.push_back(ch);
    }
  }
  std::sort(curTfi.begin(), curTfi.end(), LessByPos(pos));
  if (!fNoLocal_ && reachExhaustive(U, reach)) {
    ++nReachExh;
    return reach;
  }
  std::map<std::vector<int>, uint64_t>::iterator it = reachCache.find(U);
  if (it != reachCache.end()) return it->second;

  // The cone is too large for that.  Patterns that a small window around
  // the leaves cannot produce are unreachable; ask the solver about the
  // remaining patterns that the simulation has not produced.
  uint64_t upper = fNoLocal_ ? ~0ULL : reachUpper(U);
  int as[KMAX];
  bool fLoaded = false;
  for (int u = 0; u < nPat; ++u) {
    if (((reach >> u) & 1) || !((upper >> u) & 1)) continue;
    if (!fLoaded) {
      cx = &gs_;
      if (!cx->live) satStart();
      for (int i = 0; i < n; ++i) satCone(U[i]);
      fLoaded = true;
    }
    for (int i = 0; i < n; ++i) as[i] = Abc_Var2Lit(U[i], !((u >> (n - 1 - i)) & 1));
    ++nSatCalls;
    int st = cx->sat.solve(as, n);
    if (st == 1) {
      loadModel();
      for (int round = 0; round < 16; ++round) {
        uint64_t old = reach;
        simNeighbors();
        for (int bit = 0; bit < 64; ++bit) {
          int uu = 0;
          for (int i = 0; i < n; ++i) uu = (uu << 1) | (int)((val1[U[i]] >> bit) & 1);
          reach |= 1ULL << uu;
        }
        if (reach == old && round >= 3) break;
      }
    } else {  // a fact about the network: keep it
      for (int i = 0; i < n; ++i) as[i] = Abc_LitNot(as[i]);
      satClause(as, n, false);
    }
  }
  reachCache[U] = reach;
  return reach;
}


static inline int and3(int a, int b) {
  if (a == 0 || b == 0) return 0;
  return (a == 1 && b == 1) ? 1 : 2;
}
static inline int not3(int a, int c) { return a == 2 ? 2 : (a ^ c); }

// Three-valued values of the original network when only the leaves are
// known: U = u, everything else unknown.  Constants are propagated forward.
void KlFlex::origPropagate(const std::vector<int>& U, int u) {
  int n = (int)U.size();
  ++oStamp;
  stk.clear();
  for (int i = 0; i < n; ++i) {
    o3[U[i]] = (unsigned char)((u >> (n - 1 - i)) & 1);
    o3Stamp[U[i]] = oStamp;
  }
  for (int i = 0; i < n; ++i)
    for (int e = foBeg[U[i]]; e < foBeg[U[i] + 1]; ++e) stk.push_back(foAdj[e]);
  while (!stk.empty()) {
    int w = stk.back();
    stk.pop_back();
    if (o3Stamp[w] == oStamp) continue;
    int v = and3(not3(O3(f0[w]), c0[w]), not3(O3(f1[w]), c1[w]));
    if (v == 2) continue;
    o3[w] = (unsigned char)v;
    o3Stamp[w] = oStamp;
    for (int e = foBeg[w]; e < foBeg[w + 1]; ++e)
      if (o3Stamp[foAdj[e]] != oStamp) stk.push_back(foAdj[e]);
  }
}

// Sufficient test for "forcing the roots B to c cannot be observed when the
// leaves show the value of the last origPropagate()".  The nodes whose value
// may differ from the original network are followed in topological order.
// For each of them the original and the forced value are computed as
// functions (64-bit truth tables) of at most six side signals, which are
// treated as free variables; a node whose two functions are equal stops the
// difference.  If the difference dies out before reaching a PO, the pair is
// allowed (free variables only over-approximate what the side signals can
// do, so the test is sound but not complete).
bool KlFlex::localAllowed(const std::vector<int>& B, int c) {
  static const uint64_t kProj[6] = {
      0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
      0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  int m = (int)B.size();
  ++fStamp;
  heap.clear();
  HeapByPos cmp(pos);
  for (int j = 0; j < m; ++j) {
    int cj = (c >> (m - 1 - j)) & 1;
    int oj = O3(B[j]);
    if (oj == 2) return false;
    ttO[B[j]] = oj ? ~0ULL : 0ULL;
    ttF[B[j]] = cj ? ~0ULL : 0ULL;
    ttStamp[B[j]] = fStamp;
    if (cj == oj) continue;
    if (poFan[B[j]]) return false;
    for (int e = foBeg[B[j]]; e < foBeg[B[j] + 1]; ++e) {
      int z = foAdj[e];
      if (rootIdx[z] >= 0 || qStamp[z] == fStamp) continue;
      qStamp[z] = fStamp;
      heap.push_back(z);
      std::push_heap(heap.begin(), heap.end(), cmp);
    }
  }
  int cnt = 0, nv = 0;
  while (!heap.empty()) {
    std::pop_heap(heap.begin(), heap.end(), cmp);
    int w = heap.back();
    heap.pop_back();
    uint64_t to[2], tf[2];
    for (int e = 0; e < 2; ++e) {
      int t = e ? f1[w] : f0[w];
      if (ttStamp[t] != fStamp) {  // a side signal: same value in both networks
        int v = O3(t);
        uint64_t x;
        if (v != 2) {
          x = v ? ~0ULL : 0ULL;
        } else if (isAnd[t] && ttStamp[f0[t]] == fStamp && ttStamp[f1[t]] == fStamp &&
                   ttO[f0[t]] == ttF[f0[t]] && ttO[f1[t]] == ttF[f1[t]]) {
          x = (ttO[f0[t]] ^ (c0[t] ? ~0ULL : 0ULL)) & (ttO[f1[t]] ^ (c1[t] ? ~0ULL : 0ULL));
        } else {
          if (nv == 6) return false;
          x = kProj[nv++];
        }
        ttO[t] = ttF[t] = x;
        ttStamp[t] = fStamp;
      }
      uint64_t mk = (e ? c1[w] : c0[w]) ? ~0ULL : 0ULL;
      to[e] = ttO[t] ^ mk;
      tf[e] = ttF[t] ^ mk;
    }
    ttO[w] = to[0] & to[1];
    ttF[w] = tf[0] & tf[1];
    ttStamp[w] = fStamp;
    if (ttO[w] == ttF[w]) continue;  // the difference stops here
    if (poFan[w] || ++cnt > 400) return false;
    for (int e = foBeg[w]; e < foBeg[w + 1]; ++e) {
      int z = foAdj[e];
      if (rootIdx[z] >= 0 || qStamp[z] == fStamp) continue;
      qStamp[z] = fStamp;
      heap.push_back(z);
      std::push_heap(heap.begin(), heap.end(), cmp);
    }
  }
  return true;
}

// One simulated word (val1) of the forced network under every root value;
// marks the (leaf pattern, root value) pairs that change a PO in bad[].  If
// tgt is given, the pairs whose difference reaches a node of tgt are marked
// in passed[] as well.
void KlFlex::forcedWord(const std::vector<int>& B, const std::vector<int>& U,
                        const std::vector<int>& aff, const std::vector<int>& drv,
                        uint64_t* bad, bool& fresh, const std::vector<int>* tgt,
                        uint64_t* passed) {
  int n = (int)U.size(), m = (int)B.size();
  for (int c = 0; c < (1 << m); ++c) {
    uint64_t rv[LMAX];
    for (int j = 0; j < m; ++j) rv[j] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
    for (size_t t = 0; t < aff.size(); ++t) {
      int v = aff[t];
      int a = f0[v], b = f1[v];
      uint64_t xa = (affMark[a] == affStamp) ? (rootIdx[a] >= 0 ? rv[rootIdx[a]] : fval1[a]) : val1[a];
      uint64_t xb = (affMark[b] == affStamp) ? (rootIdx[b] >= 0 ? rv[rootIdx[b]] : fval1[b]) : val1[b];
      fval1[v] = (xa ^ (c0[v] ? ~0ULL : 0ULL)) & (xb ^ (c1[v] ? ~0ULL : 0ULL));
    }
    for (int pass = 0; pass < (tgt ? 2 : 1); ++pass) {
      const std::vector<int>& lst = pass ? *tgt : drv;
      uint64_t* out = pass ? passed : bad;
      uint64_t df = 0;
      for (size_t t = 0; t < lst.size(); ++t) {
        int d = lst[t];
        df |= val1[d] ^ (rootIdx[d] >= 0 ? rv[rootIdx[d]] : fval1[d]);
      }
      while (df) {
        int bit = __builtin_ctzll(df);
        df &= df - 1;
        int uu = 0;
        for (int i = 0; i < n; ++i) uu = (uu << 1) | (int)((val1[U[i]] >> bit) & 1);
        if (!((out[uu] >> c) & 1)) {
          out[uu] |= 1ULL << c;
          if (!pass) fresh = true;
        }
      }
    }
  }
}

// Variable that implies "node d differs between the original network and
// the forced copy" (d is a root or an affected node).  With seeds, the
// original cones are not loaded but recorded (see satCopyCone).
int KlFlex::satDiffVar(int d, int pv, std::vector<int>* seeds) {
  if (cx->dvMark[d] != cx->cutStamp) {
    int fo;
    if (rootIdx[d] >= 0) {
      fo = pv + rootIdx[d];
    } else {
      satCopyCone(d, pv, seeds);
      fo = cx->copyVar[d];
    }
    int dv = satNewVar();
    int c[3];
    c[0] = Abc_Var2Lit(dv, 1), c[1] = Abc_Var2Lit(d, 0), c[2] = Abc_Var2Lit(fo, 0);
    satClause(c, 3, true);
    c[1] = Abc_Var2Lit(d, 1), c[2] = Abc_Var2Lit(fo, 1);
    satClause(c, 3, true);
    cx->dvMark[d] = cx->cutStamp;
    cx->dvVar[d] = dv;
  }
  if (seeds)
    seeds->push_back(d);
  else
    satCone(d);
  return cx->dvVar[d];
}

// Prepare a solver for the cut (U, B): variables p_j (returned: variable of
// p_0) and the variables of the forced copy, "some root is forced to a value
// different from its own value", and the exclusion of everything that is
// known already.  The cones of the leaves and the roots are loaded, or only
// recorded in seeds if that is given.
//
// fShared: use the solver shared by all cuts.  Everything that belongs to
// this cut is guarded by a fresh activation variable (cx->actVar), which has
// to be assumed in every call and is switched off for good afterwards; what
// the solver learns about the network itself stays.  Otherwise a new solver
// is started.
int KlFlex::satSetup(bool fShared, const std::vector<int>& B, const std::vector<int>& U,
                     uint64_t reach, const std::vector<int>& aff, const uint64_t* bad,
                     const uint64_t* allowed, std::vector<int>* seeds) {
  int n = (int)U.size(), m = (int)B.size();
  int nPat = 1 << n, nC = 1 << m;
  if (fShared) {
    cx = &gs_;
    // variables of retired cuts are not reused; start over when too many pile up
    if (!cx->live || cx->nVars - nObj > (satKind_ == 1 ? 1500000 : 300000)) satStart();
    ++cx->cutStamp;
    cx->guard = -1;
    cx->actVar = satNewVar();
    cx->guard = Abc_Var2Lit(cx->actVar, 1);
  } else {
    cx = &ls_;
    satStart();
  }
  for (int i = 0; i < n; ++i) {
    if (seeds)
      seeds->push_back(U[i]);
    else
      satCone(U[i]);
  }
  cx->nVars = cx->sat.firstFreeVar(cx->nVars);
  int pv = cx->nVars;  // p_j = pv + j
  cx->nVars += m;
  for (size_t t = 0; t < aff.size(); ++t) cx->copyVar[aff[t]] = cx->nVars++;
  cx->sat.setNVars(cx->nVars);
  std::vector<int> lng;
  for (int j = 0; j < m; ++j) lng.push_back(Abc_Var2Lit(satDiffVar(B[j], pv, seeds), 0));
  satClause(&lng[0], (int)lng.size(), true);
  int blk[KMAX];
  for (int u = 0; u < nPat; ++u) {
    if (!((reach >> u) & 1)) {  // the leaves never show u (a fact about the network)
      for (int i = 0; i < n; ++i) blk[i] = Abc_Var2Lit(U[i], (u >> (n - 1 - i)) & 1);
      satClause(blk, n, false);
      continue;
    }
    for (int cc = 0; cc < nC; ++cc)
      if (((bad[u] | allowed[u]) >> cc) & 1) satBlock(U, u, pv, m, cc, -1);
  }
  return pv;
}

// Clause "not (U = u and p = c)" for the current cut; extraGuard >= 0 is a
// variable that additionally has to be true for the clause to matter.
void KlFlex::satBlock(const std::vector<int>& U, int u, int pv, int m, int c, int extraGuard) {
  int blk[1 + KMAX + LMAX];
  int n = (int)U.size(), k = 0;
  if (extraGuard >= 0) blk[k++] = Abc_Var2Lit(extraGuard, 1);
  for (int i = 0; i < n; ++i) blk[k++] = Abc_Var2Lit(U[i], (u >> (n - 1 - i)) & 1);
  for (int j = 0; j < m; ++j) blk[k++] = Abc_Var2Lit(pv + j, (c >> (m - 1 - j)) & 1);
  satClause(blk, k, true);
}

// Simulate the last SAT model together with variations of it that produce
// the other open leaf patterns.
void KlFlex::spreadModel(const std::vector<int>& B, const std::vector<int>& U, uint64_t reach,
                         const std::vector<int>& aff, const std::vector<int>& drv,
                         uint64_t* bad, const uint64_t* allowed,
                         const std::vector<int>* tgt, uint64_t* passed) {
  int n = (int)U.size(), nPat = 1 << n, nC = 1 << (int)B.size();
  loadModel();
  bool fresh = false;
  for (size_t i = 0; i < pis.size(); ++i) val1[pis[i]] = modelPi[i] ? ~0ULL : 0ULL;
  simWord(&val1[0]);
  forcedWord(B, U, aff, drv, bad, fresh, tgt, passed);  // the model itself
  if (hasRep) {
    std::vector<int> combos;
    for (int uu = 0; uu < nPat; ++uu)
      if (((reach >> uu) & 1) && popcount64(bad[uu] | allowed[uu]) < nC)
        for (int r = 0; r < repCnt[uu]; ++r) combos.push_back(uu * 16 + r);
    size_t cursor = 0;
    while (cursor < combos.size()) {
      simStratified(combos, cursor, true);
      forcedWord(B, U, aff, drv, bad, fresh, tgt, passed);
    }
  } else {
    for (int round = 0; round < 16; ++round) {
      fresh = false;
      simNeighbors();
      forcedWord(B, U, aff, drv, bad, fresh, tgt, passed);
      if (!fresh && round >= 3) break;
    }
  }
}

// SAT completion: decide the pairs (u, c) that are neither known to be bad
// nor known to be allowed.  The solver gets a second copy of the fanout cone
// of the roots in which the roots are replaced by fresh variables p; all
// logic is loaded on demand.  Two kinds of questions are asked.
//
// PO question (shared solver, exact): does some loaded PO driver differ?
// The affected PO drivers are added a few at a time, the ones closest to the
// PIs first, because a difference usually shows up at a shallow PO already.
// A model is a witness that its pair is bad; when all drivers are in and
// there is no model, the remaining pairs are allowed.
//
// Frontier question (solver of its own, sound but one-sided): can a
// difference get as far as distance d from the roots, or to a PO closer than
// that?  If not, the pair is allowed.  This settles the don't cares that
// have a local reason without touching the logic behind the frontier, where
// the PO question may be very hard.  d is doubled until the frontier is past
// everything.
//
// Which question is the easy one depends on the cut, so they take turns with
// growing conflict budgets; once the frontier question has nothing left to
// try, the PO question runs without a budget.  Every model is simulated
// together with variations of it that produce the other leaf patterns, so
// that one SAT call usually settles many pairs.
void KlFlex::satComplete(const std::vector<int>& B, const std::vector<int>& U, uint64_t reach,
                         const std::vector<int>& aff, std::vector<int>& drv,
                         uint64_t* bad, uint64_t* allowed, int nOpen) {
  int n = (int)U.size(), m = (int)B.size();
  int nPat = 1 << n, nC = 1 << m;
  uint64_t full = (nC == 64) ? ~0ULL : ((1ULL << nC) - 1);
  std::sort(drv.begin(), drv.end(), LessByPos(pos));
  int maxDep = 0;
  for (size_t t = 0; t < aff.size(); ++t) maxDep = std::max(maxDep, affDep[aff[t]]);
  std::vector<int> lng;
  uint64_t old[64];

  // ---- state of the PO question (shared solver) ----
  int pvG = satSetup(true, B, U, reach, aff, bad, allowed, NULL);
  int actG = gs_.actVar;
  uint64_t toldG[64];  // pairs the shared solver has been told to exclude
  for (int u = 0; u < nPat; ++u) toldG[u] = bad[u] | allowed[u];
  std::vector<int> dl;  // "differs" literals of the PO drivers loaded so far
  size_t nd = 0, stage = 1;
  int mu = -1;          // mu -> one of the loaded PO drivers differs

  // ---- state of the frontier question (local solver) ----
  bool frontDone = fNoLocal_ || maxDep < 2;
  int pvL = -1, depth = 2, fr = -1;  // fr -> one of the targets differs
  bool fExact = false;               // the full cones are loaded
  std::vector<int> seeds, targets;
  uint64_t toldL[64], passed[64];

  for (int round = 0; nOpen > 0; ++round) {
    int scale = 1 << std::min(2 * round, 16);  // 1, 4, 16, ...

    // ---- PO question ----
    int confLimit = frontDone ? 0 : 2000 * scale;
    cx = &gs_;
    for (int uu = 0; uu < nPat; ++uu) {  // pass on what the frontier question has settled
      uint64_t nw = (bad[uu] | allowed[uu]) & ~toldG[uu];
      toldG[uu] |= nw;
      for (int c2 = 0; nw; ++c2, nw >>= 1)
        if (nw & 1) satBlock(U, uu, pvG, m, c2, -1);
    }
    bool fDecided = false;
    while (nOpen > 0) {
      if (mu < 0) {  // next stage: load more PO drivers
        if (nd == drv.size()) {  // all are in and nothing differs: the rest is allowed
          fDecided = true;
          break;
        }
        size_t target = std::min(drv.size(), stage);
        stage *= 2;
        for (; nd < target; ++nd) dl.push_back(Abc_Var2Lit(satDiffVar(drv[nd], pvG, NULL), 0));
        mu = satNewVar();
        lng.clear();
        lng.push_back(Abc_Var2Lit(mu, 1));
        lng.insert(lng.end(), dl.begin(), dl.end());
        satClause(&lng[0], (int)lng.size(), true);
      }
      int as[2];
      as[0] = Abc_Var2Lit(actG, 0);
      as[1] = Abc_Var2Lit(mu, 0);
      ++nSatCalls;
      int st = cx->sat.solve(as, 2, confLimit);
      if (st == 0) break;  // budget used up
      if (st == -1) {
        mu = -1;
        continue;
      }
      int u = 0, cc = 0;
      for (int i = 0; i < n; ++i) u = (u << 1) | cx->sat.value(U[i]);
      for (int j = 0; j < m; ++j) cc = (cc << 1) | cx->sat.value(pvG + j);
      spreadModel(B, U, reach, aff, drv, bad, allowed, NULL, NULL);
      if (!((bad[u] >> cc) & 1)) {
        // A PO differs in the model, so the simulation of the model must
        // have marked the pair.  (Never seen; kept as a safeguard so that
        // the loop always makes progress.)
        ++nModelMismatch;
        bad[u] |= 1ULL << cc;
      }
      nOpen = 0;
      for (int uu = 0; uu < nPat; ++uu) {
        if (!((reach >> uu) & 1)) continue;
        nOpen += nC - popcount64(bad[uu] | allowed[uu]);
        uint64_t nw = bad[uu] & ~toldG[uu];
        toldG[uu] |= nw;
        for (int c2 = 0; nw; ++c2, nw >>= 1)
          if (nw & 1) satBlock(U, uu, pvG, m, c2, -1);
      }
    }
    if (fDecided || nOpen == 0 || frontDone) break;  // (frontDone: there was no budget)

    // ---- frontier question ----
    // The solver first sees only the logic within a few levels of the window
    // (enough for most local don't cares, and sound: fewer clauses can only
    // make more things satisfiable).  When that is too weak - a model whose
    // difference is not confirmed by simulation - the full cones are loaded.
    if (pvL < 0) {
      pvL = satSetup(false, B, U, reach, aff, bad, allowed, &seeds);
      for (int uu = 0; uu < nPat; ++uu) toldL[uu] = bad[uu] | allowed[uu];
    }
    cx = &ls_;
    for (int uu = 0; uu < nPat; ++uu) {  // pass on what the PO question has settled
      uint64_t nw = (bad[uu] | allowed[uu]) & ~toldL[uu];
      toldL[uu] |= nw;
      for (int c2 = 0; nw; ++c2, nw >>= 1)
        if (nw & 1) satBlock(U, uu, pvL, m, c2, -1);
    }
    while (nOpen > 0 && depth <= maxDep) {
      if (fr < 0) {  // next stage: move the frontier
        targets.clear();
        for (size_t t = 0; t < aff.size(); ++t)
          if (affDep[aff[t]] == depth) targets.push_back(aff[t]);
        for (size_t t = 0; t < drv.size(); ++t)
          if (affDep[drv[t]] < depth) targets.push_back(drv[t]);
        fr = satNewVar();
        lng.clear();
        lng.push_back(Abc_Var2Lit(fr, 1));
        for (size_t t = 0; t < targets.size(); ++t)
          lng.push_back(Abc_Var2Lit(satDiffVar(targets[t], pvL, fExact ? NULL : &seeds), 0));
        satClause(&lng[0], (int)lng.size(), true);
        if (!fExact) satConeBounded(seeds, 6);
        memset(passed, 0, sizeof(passed));
      }
      int nTodo = 0;  // open pairs not known to get past the frontier
      for (int uu = 0; uu < nPat; ++uu)
        if ((reach >> uu) & 1) nTodo += nC - popcount64(bad[uu] | allowed[uu] | passed[uu]);
      int st = -1;
      while (nTodo > 0) {
        int as = Abc_Var2Lit(fr, 0);
        ++nSatCalls;
        st = cx->sat.solve(&as, 1, 20000 * scale);
        if (st != 1) break;
        int u = 0, cc = 0;
        for (int i = 0; i < n; ++i) u = (u << 1) | cx->sat.value(U[i]);
        for (int j = 0; j < m; ++j) cc = (cc << 1) | cx->sat.value(pvL + j);
        memcpy(old, passed, sizeof(old));
        spreadModel(B, U, reach, aff, drv, bad, allowed, &targets, passed);
        if (!(((bad[u] | passed[u]) >> cc) & 1)) {
          if (!fExact) {  // the model is an artefact of the missing logic
            for (size_t t = 0; t < seeds.size(); ++t) satCone(seeds[t]);
            fExact = true;
          } else {  // (never seen: with all the logic loaded the model is a real input)
            ++nModelMismatch;
            passed[u] |= 1ULL << cc;
          }
        }
        nOpen = nTodo = 0;
        for (int uu = 0; uu < nPat; ++uu) {
          if (!((reach >> uu) & 1)) continue;
          nOpen += nC - popcount64(bad[uu] | allowed[uu]);
          nTodo += nC - popcount64(bad[uu] | allowed[uu] | passed[uu]);
          uint64_t nb = bad[uu] & ~toldL[uu];  // bad for good
          toldL[uu] |= nb;
          uint64_t np = passed[uu] & ~old[uu] & ~bad[uu] & ~allowed[uu];  // undecided at this stage
          for (int c2 = 0; c2 < nC; ++c2) {
            if ((nb >> c2) & 1)
              satBlock(U, uu, pvL, m, c2, -1);
            else if ((np >> c2) & 1)
              satBlock(U, uu, pvL, m, c2, fr);
          }
        }
      }
      if (st == 0) break;  // budget used up: this stage is resumed in the next round
      if (st == -1 && nTodo > 0) {
        // no difference gets to the frontier for the remaining pairs: allowed
        nOpen = 0;
        for (int uu = 0; uu < nPat; ++uu) {
          if (!((reach >> uu) & 1)) continue;
          uint64_t nw = ~(bad[uu] | allowed[uu] | passed[uu]) & full;
          allowed[uu] |= nw;
          toldL[uu] |= nw;
          nLocal += popcount64(nw);
          for (int c2 = 0; nw; ++c2, nw >>= 1)
            if (nw & 1) satBlock(U, uu, pvL, m, c2, -1);
          nOpen += nC - popcount64(bad[uu] | allowed[uu]);
        }
      }
      int c = Abc_Var2Lit(fr, 1);  // retire the stage
      satClause(&c, 1, false);
      fr = -1;
      depth *= 2;
    }
    if (depth > maxDep) frontDone = true;
  }
  // switch this cut off in the shared solver
  cx = &gs_;
  int c = Abc_Var2Lit(actG, 1);
  satClause(&c, 1, false);
  cx->actVar = cx->guard = -1;
}

// Flexibility of (U, B) where B are the visible nodes of the region:
// bad[u] = set of root values c for which some PI assignment producing the
// leaf pattern u changes a PO.  reachOf(U) must have been called before.
void KlFlex::flexCore(const std::vector<int>& B, const std::vector<int>& U,
                      uint64_t reach, uint64_t* bad) {
  int n = (int)U.size(), m = (int)B.size();
  int nPat = 1 << n, nC = 1 << m;
  memset(bad, 0, 64 * sizeof(uint64_t));

  // affected nodes: transitive fanout of the roots (roots excluded)
  ++affStamp;
  for (int j = 0; j < m; ++j) {
    affMark[B[j]] = affStamp;
    rootIdx[B[j]] = j;
  }
  // (breadth first, which also gives the distance of each node from the roots)
  std::vector<int> aff, drv;
  for (int j = 0; j < m; ++j) {
    affDep[B[j]] = 0;
    if (poFan[B[j]]) drv.push_back(B[j]);
  }
  for (size_t h = 0; h < (size_t)m + aff.size(); ++h) {
    int x = h < (size_t)m ? B[h] : aff[h - m];
    for (int e = foBeg[x]; e < foBeg[x + 1]; ++e) {
      int z = foAdj[e];
      if (affMark[z] == affStamp) continue;
      affMark[z] = affStamp;
      rootIdx[z] = -1;
      affDep[z] = affDep[x] + 1;
      aff.push_back(z);
      if (poFan[z]) drv.push_back(z);
    }
  }
  if (drv.empty()) return;  // the roots do not reach any PO
  std::sort(aff.begin(), aff.end(), LessByPos(pos));

  // ---- simulation of the forced network under every root value ----
  abctime tp = Abc_Clock();
  for (int c = 0; c < nC; ++c) {
    uint64_t rv[LMAX];
    for (int j = 0; j < m; ++j) rv[j] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
    for (size_t t = 0; t < aff.size(); ++t) {
      int v = aff[t];
      int a = f0[v], b = f1[v];
      uint64_t ma = c0[v] ? ~0ULL : 0ULL, mb = c1[v] ? ~0ULL : 0ULL;
      uint64_t* o = &fval[(size_t)v * W];
      bool ra = affMark[a] == affStamp && rootIdx[a] >= 0;
      bool rb = affMark[b] == affStamp && rootIdx[b] >= 0;
      const uint64_t* pa = (affMark[a] == affStamp) ? &fval[(size_t)a * W] : &val[(size_t)a * W];
      const uint64_t* pb = (affMark[b] == affStamp) ? &fval[(size_t)b * W] : &val[(size_t)b * W];
      if (ra && rb) {
        uint64_t x = (rv[rootIdx[a]] ^ ma) & (rv[rootIdx[b]] ^ mb);
        for (int w = 0; w < W; ++w) o[w] = x;
      } else if (ra) {
        uint64_t x = rv[rootIdx[a]] ^ ma;
        for (int w = 0; w < W; ++w) o[w] = x & (pb[w] ^ mb);
      } else if (rb) {
        uint64_t x = rv[rootIdx[b]] ^ mb;
        for (int w = 0; w < W; ++w) o[w] = (pa[w] ^ ma) & x;
      } else {
        for (int w = 0; w < W; ++w) o[w] = (pa[w] ^ ma) & (pb[w] ^ mb);
      }
    }
    for (int w = 0; w < W; ++w) diff[w] = 0;
    for (size_t t = 0; t < drv.size(); ++t) {
      int d = drv[t];
      const uint64_t* o = &val[(size_t)d * W];
      if (rootIdx[d] >= 0) {
        uint64_t x = rv[rootIdx[d]];
        for (int w = 0; w < W; ++w) diff[w] |= o[w] ^ x;
      } else {
        const uint64_t* f = &fval[(size_t)d * W];
        for (int w = 0; w < W; ++w) diff[w] |= o[w] ^ f[w];
      }
    }
    bool any = false;
    for (int w = 0; w < W && !any; ++w) any = diff[w] != 0;
    if (!any) continue;
    for (int u = 0; u < nPat; ++u) {
      if (!((reach >> u) & 1)) continue;
      const uint64_t* s = &sel[(size_t)u * W];
      for (int w = 0; w < W; ++w)
        if (s[w] & diff[w]) {
          bad[u] |= 1ULL << c;
          break;
        }
    }
  }
  tSim += Abc_Clock() - tp;
  if (exh) return;  // the simulation was exhaustive: bad[] is exact
  tp = Abc_Clock();

  // ---- pairs that are allowed for local reasons ----
  uint64_t allowed[64];
  int nOpen = 0;
  for (int u = 0; u < nPat; ++u) {
    allowed[u] = 0;
    if (!((reach >> u) & 1)) continue;
    origPropagate(U, u);
    int cOrig = 0;
    bool known = true;
    for (int j = 0; j < m; ++j) {
      int v = O3(B[j]);
      if (v == 2) known = false;
      cOrig = (cOrig << 1) | (v & 1);
    }
    if (known) allowed[u] |= 1ULL << cOrig;  // the roots keep their own values
    for (int c = 0; c < nC; ++c) {
      if (((bad[u] | allowed[u]) >> c) & 1) continue;
      if (known && !fNoLocal_ && localAllowed(B, c)) {
        allowed[u] |= 1ULL << c;
        ++nLocal;
      } else {
        ++nOpen;
      }
    }
  }
  tLocal += Abc_Clock() - tp;
  if (nOpen == 0) return;
  tp = Abc_Clock();

  // ---- more simulation, aimed at the leaf patterns that are still open ----
  std::vector<int> combos;
  bool fresh = false;
  for (int pass = 0; pass < 2 && nOpen > 0; ++pass) {
    // pass 0: random patterns; pass 1: around the recent SAT models
    size_t nSrc = pass == 0 ? 8 : witnessPool.size();
    for (size_t t = 0; t < nSrc && nOpen > 0; ++t) {
      if (pass == 1) modelPi = witnessPool[t];
      if (hasRep) {
        combos.clear();
        for (int u = 0; u < nPat; ++u)
          if (((reach >> u) & 1) && popcount64(bad[u] | allowed[u]) < nC)
            for (int r = 0; r < repCnt[u]; ++r) combos.push_back(u * 16 + r);
        size_t cursor = 0;
        while (cursor < combos.size()) {
          simStratified(combos, cursor, pass == 1);
          forcedWord(B, U, aff, drv, bad, fresh);
          if (pass == 0 || cursor >= 256) break;
        }
      } else if (pass == 1) {
        for (int round = 0; round < 4; ++round) {
          simNeighbors();
          forcedWord(B, U, aff, drv, bad, fresh);
        }
      } else {
        break;  // no recorded support assignments: nothing better than val[]
      }
      nOpen = 0;
      for (int u = 0; u < nPat; ++u)
        if ((reach >> u) & 1) nOpen += nC - popcount64(bad[u] | allowed[u]);
    }
  }
  tAim += Abc_Clock() - tp;
  if (nOpen == 0) return;
  nSatPairs += nOpen;
  tp = Abc_Clock();
  satComplete(B, U, reach, aff, drv, bad, allowed, nOpen);
  tSat += Abc_Clock() - tp;
}


void KlFlex::outputSolution(const Solution& s) {
  // M, U and the visible nodes B of the union
  std::vector<int> M, U, nodes;
  for (int i = 0; i < s.cnt; ++i) {
    const Region& r = regs[s.idx[i]];
    regionNodes(r, nodes);
    M.insert(M.end(), nodes.begin(), nodes.end());
    U.insert(U.end(), r.leaf, r.leaf + r.n);
  }
  std::sort(U.begin(), U.end());
  U.erase(std::unique(U.begin(), U.end()), U.end());
  std::sort(M.begin(), M.end());
  ++bfsStamp;
  for (size_t i = 0; i < M.size(); ++i) bfsMark[M[i]] = bfsStamp;
  std::vector<int> B, rest;
  for (size_t i = 0; i < M.size(); ++i) {
    int x = M[i];
    bool visible = poFan[x] != 0 || foBeg[x] == foBeg[x + 1];
    for (int e = foBeg[x]; e < foBeg[x + 1] && !visible; ++e)
      visible = bfsMark[foAdj[e]] != bfsStamp;
    if (visible)
      B.push_back(x);
    else
      rest.push_back(x);
  }
  if ((int)B.size() > L) return;  // cannot happen
  int n = (int)U.size(), mB = (int)B.size();
  int nPat = 1 << n;
  abctime tr = Abc_Clock();
  uint64_t reach = reachOf(U);
  tReach += Abc_Clock() - tr;
  uint64_t bad[64];
  flexCore(B, U, reach, bad);

  // Every root set V = B + (up to L - |B| further nodes of M).  A root that
  // is not visible is read only inside M, and every path from it to a PO
  // leaves M through a visible root, which is forced as well; hence its
  // forced value is irrelevant and A_V(u) = A_B(u) x {0,1}^(|V| - |B|).
  int extra = std::min(L - mB, (int)rest.size());
  std::vector<int> pick, V;
  for (int e = 0; e <= extra; ++e) {
    pick.resize(e);
    for (int i = 0; i < e; ++i) pick[i] = i;
    while (true) {
      V = B;
      for (int i = 0; i < e; ++i) V.push_back(rest[pick[i]]);
      std::sort(V.begin(), V.end());
      if (printed.insert(std::make_pair(V, U)).second) {
        int m = (int)V.size(), nC = 1 << m;
        uint64_t full = (nC == 64) ? ~0ULL : ((1ULL << nC) - 1);
        // bit position (from the MSB side) of each root of B inside V
        int where[LMAX];
        for (int j = 0, q = 0; j < m; ++j)
          if (q < mB && V[j] == B[q]) where[q++] = j;
        for (int j = 0; j < m; ++j) printf("%s%d", j ? " " : "", V[j]);
        printf(":");
        for (int i = 0; i < n; ++i) printf(" %d", U[i]);
        printf(":");
        for (int u = 0; u < nPat; ++u) {
          uint64_t F = full;
          if ((reach >> u) & 1) {
            F = 0;
            for (int c = 0; c < nC; ++c) {
              int cB = 0;  // the value that c gives to the roots of B
              for (int q = 0; q < mB; ++q) cB = (cB << 1) | ((c >> (m - 1 - where[q])) & 1);
              if (!((bad[u] >> cB) & 1)) F |= 1ULL << c;
            }
          }
          printf(" %llX", (unsigned long long)F);
        }
        printf("\n");
        ++nLines;
      }
      int i = e - 1;
      while (i >= 0 && pick[i] == (int)rest.size() - e + i) --i;
      if (i < 0) break;
      ++pick[i];
      for (int j = i + 1; j < e; ++j) pick[j] = pick[j - 1] + 1;
    }
  }
}

void KlFlex::run() {
  if (K < 2 || order.empty()) return;
  abctime t0 = Abc_Clock();
  enumCuts();
  abctime t1 = Abc_Clock();
  if (fVerbose_) fprintf(stderr, "[kl_flex] cuts=%d (%.2fs)\n", (int)pool.size(), 1.0 * (t1 - t0) / CLOCKS_PER_SEC);
  inM.assign(nObj, 0);
  isLeaf.assign(nObj, 0);
  isTop.assign(nObj, 0);
  banned.assign(nObj, 0);
  vis.assign(nObj, 0);
  cutMark.assign(nObj, 0);
  bfsMark.assign(nObj, 0);
  k3Mark.assign(nObj, 0);
  visStamp = cutStamp = bfsStamp = k3Stamp = 0;
  nStates = 0;
  lbBest = 0;
  // largest cone of any cut (for the bounds of the search)
  coneMax = 0;
  for (size_t oi = 0; oi < order.size(); ++oi) {
    int v = order[oi];
    for (int ci = cb[v]; ci < ce[v]; ++ci) {
      const Cut& C = pool[ci];
      ++cutStamp;
      for (int i = 0; i < C.n; ++i) cutMark[C.leaf[i]] = cutStamp;
      ++visStamp;
      stk.clear();
      stk.push_back(v);
      vis[v] = visStamp;
      int cnt = 0;
      while (!stk.empty()) {
        int x = stk.back();
        stk.pop_back();
        ++cnt;
        for (int e = 0; e < 2; ++e) {
          int ch = e ? f1[x] : f0[x];
          if (cutMark[ch] == cutStamp || vis[ch] == visStamp) continue;
          vis[ch] = visStamp;
          stk.push_back(ch);
        }
      }
      if (cnt > coneMax) coneMax = cnt;
    }
  }
  // Searches with fewer roots first: they are cheap and give a good lower
  // bound of the optimum, which prunes the full search.
  for (int lp = 1; lp < L; ++lp) enumRegions(lp, false);
  enumRegions(L, true);
  abctime t2 = Abc_Clock();
  if (fVerbose_) fprintf(stderr, "[kl_flex] states=%lld regions=%d (%.2fs)\n", nStates, (int)regs.size(), 1.0 * (t2 - t1) / CLOCKS_PER_SEC);
  if (regs.empty()) return;
  combine();
  abctime t3 = Abc_Clock();
  if (fVerbose_) fprintf(stderr, "[kl_flex] max_size=%d unions=%d (%.2fs)\n", best, (int)sols.size(), 1.0 * (t3 - t2) / CLOCKS_PER_SEC);
  flexInit();
  for (size_t i = 0; i < sols.size(); ++i) {
    outputSolution(sols[i]);
    if (fVerbose_ && (i % 50 == 49 || Abc_Clock() - t3 > 5 * CLOCKS_PER_SEC * (1 + (long long)i)))
      fprintf(stderr, "[kl_flex] flex %d/%d lines=%lld sat=%lld (%.2fs) reach %.2f sim %.2f local %.2f aim %.2f sat %.2f\n", (int)i + 1, (int)sols.size(), nLines, nSatCalls, 1.0 * (Abc_Clock() - t3) / CLOCKS_PER_SEC,
              1.0 * tReach / CLOCKS_PER_SEC, 1.0 * tSim / CLOCKS_PER_SEC, 1.0 * tLocal / CLOCKS_PER_SEC, 1.0 * tAim / CLOCKS_PER_SEC, 1.0 * tSat / CLOCKS_PER_SEC);
  }
  abctime t4 = Abc_Clock();
  fflush(stdout);
  if (fVerbose_) {
    fprintf(stderr, "[kl_flex] and=%d cuts=%d states=%lld regions=%d max_size=%d unions=%d lines=%lld\n",
            (int)order.size(), (int)pool.size(), nStates, (int)regs.size(), best,
            (int)sols.size(), nLines);
    fprintf(stderr, "[kl_flex] sim=%s words=%d sat_calls=%lld local_proofs=%lld sat_pairs=%lld reach_by_cone=%lld model_mismatch=%lld\n",
            exh ? "exhaustive" : "random", W, nSatCalls, nLocal, nSatPairs, nReachExh, nModelMismatch);
    fprintf(stderr, "[kl_flex] time: cuts %.2fs, regions %.2fs, combine %.2fs, flex %.2fs\n",
            1.0 * (t1 - t0) / CLOCKS_PER_SEC, 1.0 * (t2 - t1) / CLOCKS_PER_SEC,
            1.0 * (t3 - t2) / CLOCKS_PER_SEC, 1.0 * (t4 - t3) / CLOCKS_PER_SEC);
  }
}

// ---------------------------------------------------------------------------
// Command
// ---------------------------------------------------------------------------
int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  bool fNoExh = false, fNoLocal = false, fVerbose = false;
  int satKind = 1;
  int c, k, l;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "sbnvh")) != EOF) {
    switch (c) {
      case 's':
        fNoExh = true;
        break;
      case 'b':
        satKind = 0;
        break;
      case 'n':
        fNoLocal = true;
        break;
      case 'v':
        fVerbose = true;
        break;
      default:
        goto usage;
    }
  }
  if (globalUtilOptind + 2 != argc) goto usage;
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > KMAX || l < 1 || l > LMAX) {
    Abc_Print(-1, "lsv_kl_flex: need 1 <= k <= %d and 1 <= l <= %d.\n", KMAX, LMAX);
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run \"strash\" first).\n");
    return 1;
  }
  {
    KlFlex kl(pNtk, k, l, fNoExh, fNoLocal, satKind, fVerbose);
    kl.run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-sbnvh] <k> <l>\n");
  Abc_Print(-2, "\t        prints every maximum KL cut (at most k leaves, at most l roots)\n");
  Abc_Print(-2, "\t        of the current AIG together with its flexibility\n");
  Abc_Print(-2, "\t-s    : do not rely on exhaustive simulation over all PIs\n");
  Abc_Print(-2, "\t-b    : use the bsat solver (sat_solver) instead of CaDiCaL\n");
  Abc_Print(-2, "\t-n    : no local shortcuts (cone enumeration, local proofs): simulation and plain SAT only\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

void initKlFlex(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}
void destroyKlFlex(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t klFlexFrameInitializer = {initKlFlex, destroyKlFlex};

struct KlFlexPackageRegistrationManager {
  KlFlexPackageRegistrationManager() {
    Abc_FrameAddInitializer(&klFlexFrameInitializer);
  }
} lsvKlFlexPackageRegistrationManager;

}  // namespace
