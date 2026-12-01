// PA2: lsv_kl_flex <k> <l>
//
// Enumerates the KL cuts (U, V) of a strashed AIG with |U| <= k and |V| <= l,
// keeps the ones of maximum size |V| + |I(U, V)|, and prints the flexibility
// relation Flex(U, V) of each of them.
//
// Overview
// --------
// 1. Minimal cuts. For every node the k-feasible cuts are enumerated as in PA1,
//    but cuts that contain another cut of the same node are dropped. A cut is
//    minimal exactly when each leaf is reachable from the node without passing
//    another leaf and has a path to a PI that avoids the other leaves, i.e. when
//    it satisfies (K3) on its own. For a KL cut (U, V) the leaves that a root v
//    reaches without passing another leaf form a minimal cut of v, and so do the
//    leaves seen from every node between v and U, so the minimal cuts are all
//    that is needed to build every KL cut.
//
// 2. Bodies. Let S = V + I(U, V) be the nodes inside a KL cut. Then U is
//    exactly the set of fanins of S outside S, and V must contain the
//    "required" nodes R(S): the nodes of S that drive a PO or have a fanout
//    outside S (otherwise (K4) fails). Conversely every V with
//    R(S) <= V <= S and |V| <= l gives a KL cut with the same S, U and size.
//    So the search only looks for bodies, i.e. KL cuts whose roots are exactly
//    R(S), and the other root sets are generated at the end for the maximum
//    bodies. (Without this, a large body yields one search state for every
//    subset of its interior, which explodes for k = 6, l = 4.)
//
// 3. Connected bodies. Two roots are connected when the parts of the cut below
//    them share a node (equivalently, share a leaf). A depth-first search starts
//    from every (root, minimal cut) pair, takes that root as the smallest root,
//    and repeatedly adds a larger root together with one of its minimal cuts
//    that shares a leaf with the current leaf set. Adding the roots of a
//    connected body in breadth-first order (each with the leaves it reaches)
//    only passes through states that satisfy (K2), reach every leaf, have
//    escape paths for every leaf, are connected and have only required roots;
//    states violating any of these are therefore not expanded. States are
//    memoized, and the states that satisfy (K4) as well are recorded.
//
// 4. Combining bodies. A disconnected KL cut is the union of connected ones
//    whose node sets (S and U) are pairwise disjoint; its size is the sum of
//    theirs, (K2) and (K4) carry over, and only (K3) has to be rechecked because
//    one part's leaves may block the escape paths of another's. Combinations are
//    searched in decreasing size order with a simple bound, so only
//    combinations that can reach the maximum are tried.
//
// 5. Flexibility. For every maximum KL cut, the leaf values u and the forced
//    root values c are related through the miter of the handout: copy C is the
//    original network, copy C' has the roots replaced by free inputs p, the two
//    copies share the PIs and everything outside the transitive fanout of V,
//    and mu is the OR of the XORs of the POs reached from V. Bit-parallel
//    simulation is run first. When the cone feeding the miter has few PIs the
//    simulation is exhaustive and gives the exact answer; otherwise random
//    simulation removes most (u, c) pairs and the rest is decided by SAT with
//    assumptions on a single incremental solver per cut.

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <algorithm>
#include <utility>
#include <vector>

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

#include "lsvCut.h"

// The flexibility of one leaf value is a 2^|V|-bit mask kept in a uint64_t.
#define LSV_KL_MAX_L 6
// By default the flexibility is computed by exhaustive simulation when the
// miter cone has at most this many PIs (2^16 patterns), and by SAT otherwise.
#define LSV_KL_EXHAUSTIVE_PIS 16
// Number of 64-pattern words of random simulation run before SAT.
#define LSV_KL_RANDOM_WORDS 32

namespace {

enum { KL_OTHER = 0, KL_PI = 1, KL_AND = 2, KL_CONST = 3 };

// Elementary truth tables over the 64 bit positions of a simulation word.
const uint64_t KlElem[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull,
                            0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull,
                            0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};

inline uint64_t KlFullMask(int m) {
  return m >= 6 ? ~0ull : ((1ull << (1 << m)) - 1);
}

// ---------------------------------------------------------------------------
// A flat, read-only copy of the AIG: arrays indexed by object ID.
// ---------------------------------------------------------------------------
struct KlNet {
  int nObjs;
  std::vector<char> type;
  std::vector<int> fan0, fan1;
  std::vector<char> c0, c1;
  std::vector<char> drivesPo;
  std::vector<std::vector<int> > fanouts;  // AND-node fanouts of AND nodes
  std::vector<int> topo;                   // AND nodes, fanins first
  std::vector<int> topoIdx;                // position in topo, -1 otherwise
  std::vector<int> poDrv;                  // driver ID of every CO
};

void KlBuildNet(Abc_Ntk_t* pNtk, KlNet& N) {
  Abc_Obj_t *pObj, *pFanout;
  int i, j;
  N.nObjs = Abc_NtkObjNumMax(pNtk);
  N.type.assign(N.nObjs, KL_OTHER);
  N.fan0.assign(N.nObjs, -1);
  N.fan1.assign(N.nObjs, -1);
  N.c0.assign(N.nObjs, 0);
  N.c1.assign(N.nObjs, 0);
  N.drivesPo.assign(N.nObjs, 0);
  N.fanouts.assign(N.nObjs, std::vector<int>());
  N.topoIdx.assign(N.nObjs, -1);
  N.topo.clear();
  N.poDrv.clear();

  Abc_NtkForEachObj(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (Abc_ObjIsCi(pObj)) {
      N.type[id] = KL_PI;
    } else if (pObj->Type == ABC_OBJ_CONST1) {
      N.type[id] = KL_CONST;
    } else if (Abc_ObjIsNode(pObj) && Abc_ObjFaninNum(pObj) == 2) {
      N.type[id] = KL_AND;
      N.fan0[id] = Abc_ObjFaninId0(pObj);
      N.fan1[id] = Abc_ObjFaninId1(pObj);
      N.c0[id] = (char)Abc_ObjFaninC0(pObj);
      N.c1[id] = (char)Abc_ObjFaninC1(pObj);
    }
  }
  Abc_NtkForEachCo(pNtk, pObj, i) {
    int drv = Abc_ObjFaninId0(pObj);
    N.poDrv.push_back(drv);
    N.drivesPo[drv] = 1;
  }
  Abc_NtkForEachObj(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (N.type[id] != KL_AND) continue;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      if (N.type[Abc_ObjId(pFanout)] == KL_AND)
        N.fanouts[id].push_back(Abc_ObjId(pFanout));
    }
  }

  // Topological order by an iterative post-order DFS, so that the code does
  // not rely on the IDs being topologically sorted.
  std::vector<char> done(N.nObjs, 0);
  std::vector<std::pair<int, int> > stack;
  for (int root = 0; root < N.nObjs; ++root) {
    if (N.type[root] != KL_AND || done[root]) continue;
    stack.push_back(std::make_pair(root, 0));
    while (!stack.empty()) {
      int id = stack.back().first;
      int& next = stack.back().second;
      if (next < 2) {
        int f = next == 0 ? N.fan0[id] : N.fan1[id];
        ++next;
        if (N.type[f] == KL_AND && !done[f]) stack.push_back(std::make_pair(f, 0));
        continue;
      }
      stack.pop_back();
      if (done[id]) continue;
      done[id] = 1;
      N.topoIdx[id] = (int)N.topo.size();
      N.topo.push_back(id);
    }
  }
}

// ---------------------------------------------------------------------------
// Minimal k-feasible cuts. Same merging as PA1, plus dominance filtering: a cut
// that contains another cut of the same node is dropped (and dropped cuts are
// never needed to generate the minimal cuts of the fanouts).
// ---------------------------------------------------------------------------
void KlEnumerateMinimalCuts(const KlNet& N, int k,
                            std::vector<Lsv_CutSet_t>& vCuts) {
  Lsv_Cut_t Cut;
  vCuts.assign(N.nObjs, Lsv_CutSet_t());
  for (int id = 0; id < N.nObjs; ++id) {
    if (N.type[id] != KL_PI) continue;
    Lsv_CutSetTrivial(Cut, id);
    vCuts[id].push_back(Cut);
  }
  for (size_t t = 0; t < N.topo.size(); ++t) {
    int id = N.topo[t];
    const Lsv_CutSet_t& A = vCuts[N.fan0[id]];
    const Lsv_CutSet_t& B = vCuts[N.fan1[id]];
    Lsv_CutSet_t& R = vCuts[id];
    Lsv_CutSetTrivial(Cut, id);
    R.push_back(Cut);
    for (size_t a = 0; a < A.size(); ++a) {
      for (size_t b = 0; b < B.size(); ++b) {
        if (!Lsv_CutMerge(A[a], B[b], k, Cut)) continue;
        bool fDominated = false;
        for (size_t e = 0; e < R.size() && !fDominated; ++e)
          fDominated = Lsv_CutIsSubset(R[e], Cut);
        if (fDominated) continue;
        size_t n = 0;
        for (size_t e = 0; e < R.size(); ++e)
          if (!Lsv_CutIsSubset(Cut, R[e])) R[n++] = R[e];
        R.resize(n);
        R.push_back(Cut);
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Small helpers.
// ---------------------------------------------------------------------------
inline bool KlInArray(const int* p, int n, int x) {
  for (int i = 0; i < n; ++i)
    if (p[i] == x) return true;
  return false;
}

// Memo of search states. A state (sorted roots, sorted leaves) is stored as a
// 128-bit fingerprint in an open-addressing table: about 32 bytes per state
// instead of ~90 for a node-based set, which matters with 10^7-10^8 states.
// The chance that two of 10^8 states share a fingerprint is about 10^-22.
inline uint64_t KlMix(uint64_t x) {  // splitmix64 finalizer
  x ^= x >> 30;
  x *= 0xBF58476D1CE4E5B9ull;
  x ^= x >> 27;
  x *= 0x94D049BB133111EBull;
  return x ^ (x >> 31);
}

class KlStateSet {
 public:
  KlStateSet() { Clear(); }
  void Clear() {
    std::vector<Entry>(1 << 10).swap(tab);
    n = 0;
  }
  // Returns true if the state was not in the set (and inserts it).
  bool Insert(const int* V, int nV, const int* U, int nU) {
    uint64_t a = 0x9E3779B97F4A7C15ull ^ (uint64_t)nV;
    uint64_t b = 0xC2B2AE3D27D4EB4Full ^ ((uint64_t)nU << 8);
    for (int i = 0; i < nV; ++i) {
      a = KlMix(a ^ (uint32_t)V[i]);
      b = KlMix(b + (uint32_t)V[i] * 0xFF51AFD7ED558CCDull);
    }
    for (int i = 0; i < nU; ++i) {
      a = KlMix(a ^ ((uint64_t)(uint32_t)U[i] << 32));
      b = KlMix(b + (uint32_t)U[i] * 0xC4CEB9FE1A85EC53ull);
    }
    if (a == 0 && b == 0) b = 1;  // (0, 0) marks an empty slot
    if (2 * (n + 1) > tab.size()) Grow();
    size_t mask = tab.size() - 1, i = a & mask;
    while (tab[i].a | tab[i].b) {
      if (tab[i].a == a && tab[i].b == b) return false;
      i = (i + 1) & mask;
    }
    tab[i].a = a;
    tab[i].b = b;
    ++n;
    return true;
  }

 private:
  struct Entry {
    uint64_t a, b;
    Entry() : a(0), b(0) {}
  };
  void Grow() {
    std::vector<Entry> old(tab.size() * 2);
    old.swap(tab);
    size_t mask = tab.size() - 1;
    for (size_t j = 0; j < old.size(); ++j) {
      if (!(old[j].a | old[j].b)) continue;
      size_t i = old[j].a & mask;
      while (tab[i].a | tab[i].b) i = (i + 1) & mask;
      tab[i] = old[j];
    }
  }
  std::vector<Entry> tab;
  size_t n;
};

// A connected body: a KL cut whose roots V are exactly the required nodes.
struct KlComp {
  int nV, nU, size;
  int V[LSV_KL_MAX_L];
  int U[LSV_CUT_MAX_K];
  int rBeg, rEnd;  // its nodes (V, interior and U), sorted, in the reach pool
  int iBeg, iEnd;  // its interior nodes, in the reach pool
  uint64_t sig;    // one bit per node, for a quick disjointness test
};

inline uint64_t KlSigBit(int id) {
  return 1ull << (((uint32_t)id * 0x9E3779B1u) >> 26);
}

// A maximum KL cut to be printed.
struct KlResult {
  std::vector<int> V, U;
  int body;  // index of the maximum body (or combination) it comes from
  bool operator<(const KlResult& o) const {
    return V != o.V ? V < o.V : U < o.U;
  }
};

// ---------------------------------------------------------------------------
// The manager: holds the network view, the cuts and all scratch arrays.
// ---------------------------------------------------------------------------
class KlMan {
 public:
  KlMan(Abc_Ntk_t* pNtk, int k, int l, int nExhaustPis, int fVerbose);
  void Run();

 private:
  // enumeration
  void Expand(const int* V, int nV, const Lsv_Cut_t& U);
  bool Evaluate(const int* V, int nV, const int* U, int nU, bool* pBody);
  bool Escapes(int u, const int* U, int nU, unsigned uSign);
  bool AllEscape(const int* U, int nU);
  int ConeVolume(int w, const Lsv_Cut_t& cut);
  void AddComp(const int* V, int nV, const int* U, int nU);
  void Combine(int lastPos, std::vector<int>& chosen, int totU, int totV,
               int totSize);
  bool CompsDisjoint(const KlComp& a, const KlComp& b) const;
  bool JointEscapes(const std::vector<int>& chosen);
  void Record(const std::vector<int>& chosen, int size);

  // flexibility
  void ComputeFlex(const std::vector<int>& V, const std::vector<int>& U,
                   std::vector<uint64_t>& masks);
  void SimulateWord(const std::vector<int>& V, const std::vector<int>& U);
  int Solve(sat_solver* pSat, std::vector<lit>& assumps);

  KlNet N;
  int k, l, nExhaustPis, fVerbose;
  std::vector<Lsv_CutSet_t> vCuts;
  std::vector<std::vector<std::pair<int, int> > > vLeafIdx;
  std::vector<std::vector<int> > vVol;  // vVol[w][c] = vol(w, c)
  KlStateSet visited;   // expanded states
  KlStateSet bodySeen;  // bodies with l roots
  size_t nStates;                                 // states evaluated

  // scratch for Evaluate (generation stamps avoid clearing)
  unsigned gen, visGen;
  std::vector<unsigned> leafMark, rootMark, intMark, ownMark, visMark;
  std::vector<int> owner, stack, interior;

  // components and the current best combinations
  std::vector<KlComp> comps;
  std::vector<int> reachPool;
  std::vector<int> order;                  // comps sorted by size, descending
  std::vector<std::vector<int> > buckets;  // positions in order, by |U|
  int minU, best, bestSingle;
  std::vector<std::vector<int> > bestCombos;

  // scratch for the flexibility computation
  unsigned fgen;
  std::vector<unsigned> fRoot, fTfo, fCone;
  std::vector<int> fRootPos, fVar, fVarP;
  std::vector<int> coneNodes, conePis, primeNodes, affected;
  std::vector<uint64_t> val, val2;
  std::vector<char> produced;
  std::vector<int> c0Of;
  std::vector<uint64_t> excluded;
  // statistics
  int nFlex, nFlexExact, nSatCalls, nSatUnsat;
  abctime timeSat;
};

KlMan::KlMan(Abc_Ntk_t* pNtk, int k_, int l_, int nExhaustPis_, int fVerbose_)
    : k(k_), l(l_), nExhaustPis(nExhaustPis_), fVerbose(fVerbose_) {
  KlBuildNet(pNtk, N);
  gen = visGen = fgen = 0;
  leafMark.assign(N.nObjs, 0);
  rootMark.assign(N.nObjs, 0);
  intMark.assign(N.nObjs, 0);
  ownMark.assign(N.nObjs, 0);
  visMark.assign(N.nObjs, 0);
  owner.assign(N.nObjs, 0);
  fRoot.assign(N.nObjs, 0);
  fTfo.assign(N.nObjs, 0);
  fCone.assign(N.nObjs, 0);
  fRootPos.assign(N.nObjs, -1);
  fVar.assign(N.nObjs, -1);
  fVarP.assign(N.nObjs, -1);
  val.assign(N.nObjs, 0);
  val2.assign(N.nObjs, 0);
  minU = LSV_CUT_MAX_K;
  best = -1;
  bestSingle = 0;
  nStates = 0;
  nFlex = nFlexExact = nSatCalls = nSatUnsat = 0;
  timeSat = 0;
}

// (K3), second half: leaf u of the sorted leaf set U has a path to a PI that
// avoids every other leaf. If it has none, the leaves first met on the paths
// down from u form a cut of u with fewer than k leaves, and that cut contains
// a minimal cut of u, which the enumeration has. So u escapes exactly when no
// non-trivial minimal cut of u consists of leaves only. (This replaces a walk
// to the PIs, which is slow in deep circuits.)
bool KlMan::Escapes(int u, const int* U, int nU, unsigned uSign) {
  if (N.type[u] != KL_AND) return true;
  const Lsv_CutSet_t& cs = vCuts[u];
  Lsv_Cut_t leaves;
  leaves.uSign = uSign;
  leaves.nLeaves = nU;
  memcpy(leaves.pLeaves, U, nU * sizeof(int));
  for (size_t c = 0; c < cs.size(); ++c) {
    if (cs[c].nLeaves == 1 && cs[c].pLeaves[0] == u) continue;  // trivial
    if (Lsv_CutIsSubset(cs[c], leaves)) return false;
  }
  return true;
}

// Number of nodes reached from w without passing a leaf of cut (w included).
int KlMan::ConeVolume(int w, const Lsv_Cut_t& cut) {
  int nVol = 0;
  ++gen;
  ++visGen;
  for (int i = 0; i < cut.nLeaves; ++i) leafMark[cut.pLeaves[i]] = gen;
  stack.clear();
  stack.push_back(w);
  while (!stack.empty()) {
    int v = stack.back();
    stack.pop_back();
    if (visMark[v] == visGen || leafMark[v] == gen) continue;
    visMark[v] = visGen;
    ++nVol;
    if (N.type[v] != KL_AND) continue;
    stack.push_back(N.fan0[v]);
    stack.push_back(N.fan1[v]);
  }
  return nVol;
}

bool KlMan::AllEscape(const int* U, int nU) {
  unsigned uSign = 0;
  for (int i = 0; i < nU; ++i) uSign |= 1u << (U[i] & 31);
  for (int i = 0; i < nU; ++i)
    if (!Escapes(U[i], U, nU, uSign)) return false;
  return true;
}

// Checks the search state with roots V and leaves U (both sorted, disjoint).
// Returns false when the state cannot occur while building any connected body
// (see the overview) and must not be expanded. Otherwise returns true, leaves
// I(U, V) in `interior`, and sets *pBody when (U, V) is a KL cut whose roots
// are exactly its required nodes.
bool KlMan::Evaluate(const int* V, int nV, const int* U, int nU, bool* pBody) {
  int uf[LSV_KL_MAX_L];
  *pBody = false;
  ++gen;
  for (int i = 0; i < nU; ++i) leafMark[U[i]] = gen;
  for (int j = 0; j < nV; ++j) rootMark[V[j]] = gen;

  // (K2): walk down from every root, stopping at leaves. Each root gets its own
  // walk so that roots whose walks meet can be put in the same part.
  interior.clear();
  for (int j = 0; j < nV; ++j) uf[j] = j;
  for (int r = 0; r < nV; ++r) {
    ++visGen;
    stack.clear();
    stack.push_back(V[r]);
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      if (visMark[w] == visGen) continue;
      visMark[w] = visGen;
      if (ownMark[w] == gen) {
        int a = owner[w], b = r;
        while (uf[a] != a) a = uf[a];
        while (uf[b] != b) b = uf[b];
        uf[a] = b;
      } else {
        ownMark[w] = gen;
        owner[w] = r;
      }
      if (leafMark[w] == gen) continue;
      if (N.type[w] != KL_AND) {  // a PI (or constant) that is not a leaf
        stack.clear();
        return false;
      }
      if (rootMark[w] != gen && intMark[w] != gen) {
        intMark[w] = gen;
        interior.push_back(w);
      }
      stack.push_back(N.fan1[w]);
      stack.push_back(N.fan0[w]);
    }
  }
  // (K3), first half: every leaf is reached without passing another leaf.
  for (int i = 0; i < nU; ++i)
    if (ownMark[U[i]] != gen) return false;
  // the roots form one connected part
  for (int j = 1; j < nV; ++j) {
    int a = j, b = 0;
    while (uf[a] != a) a = uf[a];
    while (uf[b] != b) b = uf[b];
    if (a != b) return false;
  }
  // every root is required: it drives a PO or has a fanout outside S
  for (int j = 0; j < nV; ++j) {
    int r = V[j];
    if (N.drivesPo[r]) continue;
    const std::vector<int>& fo = N.fanouts[r];
    bool fExternal = fo.empty();
    for (size_t f = 0; f < fo.size() && !fExternal; ++f)
      fExternal = intMark[fo[f]] != gen && rootMark[fo[f]] != gen;
    if (!fExternal) return false;
  }
  // (K3), second half: every leaf has an escape path to a PI
  if (!AllEscape(U, nU)) return false;
  // (K4): interior nodes feed only interior nodes and roots, and no PO.
  for (size_t t = 0; t < interior.size(); ++t) {
    int w = interior[t];
    if (N.drivesPo[w]) return true;
    const std::vector<int>& fo = N.fanouts[w];
    for (size_t f = 0; f < fo.size(); ++f)
      if (intMark[fo[f]] != gen && rootMark[fo[f]] != gen) return true;
  }
  *pBody = true;
  return true;
}

void KlMan::AddComp(const int* V, int nV, const int* U, int nU) {
  KlComp c;
  c.nV = nV;
  c.nU = nU;
  c.size = nV + (int)interior.size();
  // Another part needs at least one root and two leaves (a strashed AIG has
  // no AND node with two identical fanins, so no KL cut has a single leaf).
  // A body without room for that can only be a maximum KL cut on its own,
  // so it is kept only if it is as large as the largest body seen so far.
  bool fCombinable = nU + 2 <= k && nV + 1 <= l;
  if (!fCombinable && c.size < bestSingle) return;
  if (c.size > bestSingle) bestSingle = c.size;
  memcpy(c.V, V, nV * sizeof(int));
  memcpy(c.U, U, nU * sizeof(int));
  c.rBeg = (int)reachPool.size();
  c.sig = 0;
  for (int j = 0; j < nV; ++j) reachPool.push_back(V[j]);
  for (int i = 0; i < nU; ++i) reachPool.push_back(U[i]);
  reachPool.insert(reachPool.end(), interior.begin(), interior.end());
  c.rEnd = (int)reachPool.size();
  std::sort(reachPool.begin() + c.rBeg, reachPool.end());
  for (int t = c.rBeg; t < c.rEnd; ++t) c.sig |= KlSigBit(reachPool[t]);
  c.iBeg = (int)reachPool.size();
  reachPool.insert(reachPool.end(), interior.begin(), interior.end());
  c.iEnd = (int)reachPool.size();
  comps.push_back(c);
  if (nU < minU) minU = nU;
}

// Depth-first search over connected sets of roots. V is sorted and V[0] is
// the smallest root, the one the search started from; U is the union of the
// minimal cuts chosen for the roots so far.
void KlMan::Expand(const int* V, int nV, const Lsv_Cut_t& U) {
  // States with one root are distinct (one per minimal cut), and states with
  // l roots are never expanded, so only the states in between are memoized;
  // at depth l only the bodies are, to record each of them once.
  bool fLast = (nV == l);
  if (nV > 1 && !fLast && !visited.Insert(V, nV, U.pLeaves, U.nLeaves))
    return;
  ++nStates;

  bool fBody = false;
  if (!Evaluate(V, nV, U.pLeaves, U.nLeaves, &fBody)) return;
  if (fBody &&
      (nV == 1 || !fLast || bodySeen.Insert(V, nV, U.pLeaves, U.nLeaves)))
    AddComp(V, nV, U.pLeaves, U.nLeaves);
  if (fLast) return;

  // Adding root w with cut c gives a body of at most |S| + vol(w, c) nodes.
  // With l roots it cannot be combined with anything, so it only matters if
  // it can reach the largest body found so far.
  int sizeS = nV + (int)interior.size();
  bool fNextLast = (nV + 1 == l);
  int newV[LSV_KL_MAX_L];
  Lsv_Cut_t newU;
  for (int i = 0; i < U.nLeaves; ++i) {
    int x = U.pLeaves[i];
    const std::vector<std::pair<int, int> >& idx = vLeafIdx[x];
    for (size_t e = 0; e < idx.size(); ++e) {
      int w = idx[e].first;
      if (fNextLast && sizeS + vVol[w][idx[e].second] < bestSingle) continue;
      if (w <= V[0] || KlInArray(V, nV, w) || KlInArray(U.pLeaves, U.nLeaves, w))
        continue;
      const Lsv_Cut_t& c = vCuts[w][idx[e].second];
      bool fSkip = false;
      for (int t = 0; t < c.nLeaves && !fSkip; ++t) {
        int y = c.pLeaves[t];
        // a smaller shared leaf would have produced this candidate already
        if (y < x && KlInArray(U.pLeaves, U.nLeaves, y)) fSkip = true;
        // the leaves may not contain a root
        if (KlInArray(V, nV, y)) fSkip = true;
      }
      if (fSkip || !Lsv_CutMerge(U, c, k, newU)) continue;
      int j = 0, n = 0;  // insert w into the sorted roots
      while (j < nV && V[j] < w) newV[n++] = V[j++];
      newV[n++] = w;
      while (j < nV) newV[n++] = V[j++];
      Expand(newV, nV + 1, newU);
    }
  }
}

bool KlMan::CompsDisjoint(const KlComp& a, const KlComp& b) const {
  if (!(a.sig & b.sig)) return true;
  int i = a.rBeg, j = b.rBeg;
  while (i < a.rEnd && j < b.rEnd) {
    if (reachPool[i] == reachPool[j]) return false;
    if (reachPool[i] < reachPool[j])
      ++i;
    else
      ++j;
  }
  return true;
}

bool KlMan::JointEscapes(const std::vector<int>& chosen) {
  int U[LSV_CUT_MAX_K], nU = 0;
  for (size_t t = 0; t < chosen.size(); ++t) {
    const KlComp& c = comps[chosen[t]];
    for (int i = 0; i < c.nU; ++i) U[nU++] = c.U[i];
  }
  std::sort(U, U + nU);
  return AllEscape(U, nU);
}

void KlMan::Record(const std::vector<int>& chosen, int size) {
  if (size > best) {
    best = size;
    bestCombos.clear();
  }
  if (size == best) bestCombos.push_back(chosen);
}

// Picks components in increasing position of `order` (decreasing size) so
// that every set of components is visited once.
void KlMan::Combine(int lastPos, std::vector<int>& chosen, int totU, int totV,
                    int totSize) {
  for (int nu = minU; nu <= k - totU; ++nu) {
    const std::vector<int>& bucket = buckets[nu];
    // Each later component in this bucket is at most as large as the current
    // one, so the total can grow by at most `extra` more of them.
    int remV = l - totV - 1;
    int extra = std::min((k - totU - nu) / minU, remV);
    if (extra < 0) continue;
    if (chosen.empty() && extra == 0) continue;  // could not be combined
    std::vector<int>::const_iterator it =
        std::upper_bound(bucket.begin(), bucket.end(), lastPos);
    for (; it != bucket.end(); ++it) {
      int pos = *it;
      int ci = order[pos];
      const KlComp& c = comps[ci];
      if (totSize + c.size * (1 + extra) < best) break;
      if (totV + c.nV > l) continue;
      bool fDisjoint = true;
      for (size_t t = 0; t < chosen.size() && fDisjoint; ++t)
        fDisjoint = CompsDisjoint(comps[chosen[t]], c);
      if (!fDisjoint) continue;
      chosen.push_back(ci);
      bool fOk = true;
      if (chosen.size() >= 2) {
        fOk = JointEscapes(chosen);
        if (fOk) Record(chosen, totSize + c.size);
      }
      if (fOk && totU + c.nU + minU <= k && totV + c.nV < l)
        Combine(pos, chosen, totU + c.nU, totV + c.nV, totSize + c.size);
      chosen.pop_back();
    }
  }
}

// ---------------------------------------------------------------------------
// Flexibility.
// ---------------------------------------------------------------------------

// Simulates one word of patterns (PI values already in val) on copy C and on
// copy C' for every forced value c, and records which leaf values were seen
// and which (u, c) pairs change a PO.
void KlMan::SimulateWord(const std::vector<int>& V, const std::vector<int>& U) {
  int m = (int)V.size(), n = (int)U.size();
  for (size_t t = 0; t < coneNodes.size(); ++t) {
    int w = coneNodes[t];
    uint64_t a = val[N.fan0[w]], b = val[N.fan1[w]];
    if (N.c0[w]) a = ~a;
    if (N.c1[w]) b = ~b;
    val[w] = a & b;
  }
  int uIdx[64];
  for (int bit = 0; bit < 64; ++bit) {
    int u = 0, c0 = 0;
    for (int i = 0; i < n; ++i) u = (u << 1) | (int)((val[U[i]] >> bit) & 1);
    for (int j = 0; j < m; ++j) c0 = (c0 << 1) | (int)((val[V[j]] >> bit) & 1);
    uIdx[bit] = u;
    produced[u] = 1;
    c0Of[u] = c0;
  }
  for (int c = 0; c < (1 << m); ++c) {
    for (int j = 0; j < m; ++j)
      val2[V[j]] = ((c >> (m - 1 - j)) & 1) ? ~0ull : 0ull;
    for (size_t t = 0; t < primeNodes.size(); ++t) {
      int w = primeNodes[t];
      int f0 = N.fan0[w], f1 = N.fan1[w];
      uint64_t a = fTfo[f0] == fgen ? val2[f0] : val[f0];
      uint64_t b = fTfo[f1] == fgen ? val2[f1] : val[f1];
      if (N.c0[w]) a = ~a;
      if (N.c1[w]) b = ~b;
      val2[w] = a & b;
    }
    uint64_t diff = 0;
    for (size_t t = 0; t < affected.size(); ++t) {
      int d = affected[t];
      diff |= val[d] ^ val2[d];
    }
    while (diff) {
      int bit = __builtin_ctzll(diff);
      excluded[uIdx[bit]] |= 1ull << c;
      diff &= diff - 1;
    }
  }
}

int KlMan::Solve(sat_solver* pSat, std::vector<lit>& assumps) {
  abctime clk = Abc_Clock();
  int status = sat_solver_solve(pSat, assumps.data(),
                                assumps.data() + assumps.size(), 0, 0, 0, 0);
  timeSat += Abc_Clock() - clk;
  ++nSatCalls;
  if (status == l_False) ++nSatUnsat;
  return status;
}

void KlMan::ComputeFlex(const std::vector<int>& V, const std::vector<int>& U,
                        std::vector<uint64_t>& masks) {
  int m = (int)V.size(), n = (int)U.size();
  int nU = 1 << n, nC = 1 << m;
  uint64_t full = KlFullMask(m);
  ++fgen;

  // transitive fanout of V (only AND nodes can be in it)
  int start = (int)N.topo.size();
  for (int j = 0; j < m; ++j) {
    fRoot[V[j]] = fgen;
    fRootPos[V[j]] = j;
    start = std::min(start, N.topoIdx[V[j]]);
  }
  for (size_t t = start; t < N.topo.size(); ++t) {
    int w = N.topo[t];
    if (fRoot[w] == fgen || fTfo[N.fan0[w]] == fgen || fTfo[N.fan1[w]] == fgen)
      fTfo[w] = fgen;
  }
  // POs whose value can change; their drivers are compared in the miter
  affected.clear();
  for (size_t o = 0; o < N.poDrv.size(); ++o) {
    int d = N.poDrv[o];
    if (fTfo[d] == fgen && !KlInArray(affected.data(), (int)affected.size(), d))
      affected.push_back(d);
  }
  // the cone of copy C: everything feeding U, V and the affected POs
  stack.clear();
  for (int i = 0; i < n; ++i) stack.push_back(U[i]);
  for (int j = 0; j < m; ++j) stack.push_back(V[j]);
  for (size_t t = 0; t < affected.size(); ++t) stack.push_back(affected[t]);
  coneNodes.clear();
  conePis.clear();
  std::vector<int> coneConst;
  while (!stack.empty()) {
    int w = stack.back();
    stack.pop_back();
    if (fCone[w] == fgen) continue;
    fCone[w] = fgen;
    if (N.type[w] == KL_PI) {
      conePis.push_back(w);
    } else if (N.type[w] == KL_AND) {
      coneNodes.push_back(w);
      stack.push_back(N.fan0[w]);
      stack.push_back(N.fan1[w]);
    } else {
      coneConst.push_back(w);
    }
  }
  std::sort(conePis.begin(), conePis.end());
  std::sort(coneNodes.begin(), coneNodes.end(), [this](int a, int b) {
    return N.topoIdx[a] < N.topoIdx[b];
  });
  // copy C' duplicates the cone nodes in the fanout of V (roots excluded)
  primeNodes.clear();
  for (size_t t = 0; t < coneNodes.size(); ++t) {
    int w = coneNodes[t];
    if (fTfo[w] == fgen && fRoot[w] != fgen) primeNodes.push_back(w);
  }
  for (size_t t = 0; t < coneConst.size(); ++t)
    val[coneConst[t]] = N.type[coneConst[t]] == KL_CONST ? ~0ull : 0ull;

  produced.assign(nU, 0);
  c0Of.assign(nU, 0);
  excluded.assign(nU, 0);
  masks.assign(nU, full);

  int nPis = (int)conePis.size();
  bool fExhaustive = nPis <= nExhaustPis;
  ++nFlex;
  if (fExhaustive) {
    ++nFlexExact;
    int nWords = nPis <= 6 ? 1 : 1 << (nPis - 6);
    for (int wd = 0; wd < nWords; ++wd) {
      for (int i = 0; i < nPis; ++i)
        val[conePis[i]] =
            i < 6 ? KlElem[i] : (((wd >> (i - 6)) & 1) ? ~0ull : 0ull);
      SimulateWord(V, U);
    }
    for (int u = 0; u < nU; ++u)
      if (produced[u]) masks[u] = full & ~excluded[u];
    return;
  }

  // random simulation first
  uint64_t seed = 0x2545F4914F6CDD1Dull;
  for (int wd = 0; wd < LSV_KL_RANDOM_WORDS; ++wd) {
    for (int i = 0; i < nPis; ++i) {
      seed ^= seed << 13;
      seed ^= seed >> 7;
      seed ^= seed << 17;
      val[conePis[i]] = seed;
    }
    SimulateWord(V, U);
  }

  // SAT on the miter for whatever simulation could not decide
  bool fUndecided = false;
  for (int u = 0; u < nU && !fUndecided; ++u)
    fUndecided = !produced[u] ||
                 (excluded[u] | (1ull << c0Of[u])) != full;
  if (!fUndecided) {
    for (int u = 0; u < nU; ++u) masks[u] = full & ~excluded[u];
    return;
  }
  sat_solver* pSat = sat_solver_new();
  int nVars = 0;
  for (int i = 0; i < nPis; ++i) fVar[conePis[i]] = nVars++;
  for (size_t t = 0; t < coneConst.size(); ++t) fVar[coneConst[t]] = nVars++;
  for (size_t t = 0; t < coneNodes.size(); ++t) fVar[coneNodes[t]] = nVars++;
  for (size_t t = 0; t < primeNodes.size(); ++t) fVarP[primeNodes[t]] = nVars++;
  for (int j = 0; j < m; ++j) fVarP[V[j]] = nVars++;  // the new inputs p_j
  int xorBase = nVars;
  nVars += (int)affected.size();
  int muVar = nVars++;
  sat_solver_setnvars(pSat, nVars);

  for (size_t t = 0; t < coneConst.size(); ++t)
    sat_solver_add_const(pSat, fVar[coneConst[t]],
                         N.type[coneConst[t]] == KL_CONST ? 0 : 1);
  for (size_t t = 0; t < coneNodes.size(); ++t) {
    int w = coneNodes[t];
    sat_solver_add_and(pSat, fVar[w], fVar[N.fan0[w]], fVar[N.fan1[w]],
                       N.c0[w], N.c1[w], 0);
  }
  for (size_t t = 0; t < primeNodes.size(); ++t) {
    int w = primeNodes[t];
    int f0 = N.fan0[w], f1 = N.fan1[w];
    int v0 = fTfo[f0] == fgen ? fVarP[f0] : fVar[f0];
    int v1 = fTfo[f1] == fgen ? fVarP[f1] : fVar[f1];
    sat_solver_add_and(pSat, fVarP[w], v0, v1, N.c0[w], N.c1[w], 0);
  }
  std::vector<lit> clause;
  clause.push_back(toLitCond(muVar, 1));
  for (size_t t = 0; t < affected.size(); ++t) {
    int d = affected[t];
    sat_solver_add_xor(pSat, xorBase + (int)t, fVar[d], fVarP[d], 0);
    clause.push_back(toLitCond(xorBase + (int)t, 0));
  }
  sat_solver_addclause(pSat, clause.data(), clause.data() + clause.size());

  std::vector<lit> assumps;
  for (int u = 0; u < nU; ++u) {
    assumps.clear();
    for (int i = 0; i < n; ++i)
      assumps.push_back(toLitCond(fVar[U[i]], !((u >> (n - 1 - i)) & 1)));
    if (!produced[u]) {
      int status = Solve(pSat, assumps);
      if (status == l_False) continue;  // satisfiability don't care
      assert(status == l_True);
      int c0 = 0;
      for (int j = 0; j < m; ++j)
        c0 = (c0 << 1) | sat_solver_var_value(pSat, fVar[V[j]]);
      produced[u] = 1;
      c0Of[u] = c0;
    }
    size_t nBase = assumps.size();
    for (int c = 0; c < nC; ++c) {
      if (c == c0Of[u] || ((excluded[u] >> c) & 1)) continue;
      assumps.resize(nBase);
      for (int j = 0; j < m; ++j)
        assumps.push_back(toLitCond(fVarP[V[j]], !((c >> (m - 1 - j)) & 1)));
      assumps.push_back(toLitCond(muVar, 0));
      int status = Solve(pSat, assumps);
      assert(status != l_Undef);
      if (status == l_True) excluded[u] |= 1ull << c;
    }
    masks[u] = full & ~excluded[u];
  }
  sat_solver_delete(pSat);
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------
void KlMan::Run() {
  abctime clk = Abc_Clock();
  KlEnumerateMinimalCuts(N, k, vCuts);

  // leaf -> (node, cut) index over the non-trivial cuts of AND nodes
  vLeafIdx.assign(N.nObjs, std::vector<std::pair<int, int> >());
  size_t nCuts = 0;
  for (size_t t = 0; t < N.topo.size(); ++t) {
    int w = N.topo[t];
    for (size_t c = 0; c < vCuts[w].size(); ++c) {
      const Lsv_Cut_t& cut = vCuts[w][c];
      if (cut.nLeaves == 1 && cut.pLeaves[0] == w) continue;
      ++nCuts;
      for (int i = 0; i < cut.nLeaves; ++i)
        vLeafIdx[cut.pLeaves[i]].push_back(std::make_pair(w, (int)c));
    }
  }
  abctime clkCuts = Abc_Clock();

  // vol(w, c): number of nodes of the cone of w above its cut c
  vVol.assign(N.nObjs, std::vector<int>());
  std::vector<std::pair<int, std::pair<int, int> > > starts;
  for (size_t t = 0; t < N.topo.size(); ++t) {
    int w = N.topo[t];
    vVol[w].assign(vCuts[w].size(), 1);
    for (size_t c = 0; c < vCuts[w].size(); ++c) {
      const Lsv_Cut_t& cut = vCuts[w][c];
      if (cut.nLeaves == 1 && cut.pLeaves[0] == w) continue;
      vVol[w][c] = ConeVolume(w, cut);
      starts.push_back(std::make_pair(-vVol[w][c], std::make_pair(w, (int)c)));
    }
  }
  // Connected bodies. Large cones first, so that the bound in Expand gets
  // tight early; the result does not depend on the order.
  std::sort(starts.begin(), starts.end());
  for (size_t t = 0; t < starts.size(); ++t) {
    int w = starts[t].second.first;
    Expand(&w, 1, vCuts[w][starts[t].second.second]);
  }
  visited.Clear();
  bodySeen.Clear();
  abctime clkEnum = Abc_Clock();
  if (fVerbose) {
    printf("[lsv_kl_flex] k = %d, l = %d, AND nodes = %d\n", k, l,
           (int)N.topo.size());
    printf("[lsv_kl_flex] minimal cuts = %d, search states = %d, connected bodies = %d\n",
           (int)nCuts, (int)nStates, (int)comps.size());
    Abc_PrintTime(1, "[lsv_kl_flex] cuts       ", clkCuts - clk);
    Abc_PrintTime(1, "[lsv_kl_flex] bodies     ", clkEnum - clkCuts);
    fflush(stdout);
  }

  // maximum over single components and combinations of components
  order.resize(comps.size());
  for (size_t i = 0; i < comps.size(); ++i) order[i] = (int)i;
  std::stable_sort(order.begin(), order.end(), [this](int a, int b) {
    return comps[a].size > comps[b].size;
  });
  best = -1;
  bestCombos.clear();
  for (size_t p = 0; p < order.size(); ++p) {
    std::vector<int> one(1, order[p]);
    Record(one, comps[order[p]].size);
  }
  if (!comps.empty() && 2 * minU <= k && l >= 2) {
    buckets.assign(k + 1, std::vector<int>());
    for (size_t p = 0; p < order.size(); ++p)
      buckets[comps[order[p]].nU].push_back((int)p);
    std::vector<int> chosen;
    Combine(-1, chosen, 0, 0, 0);
  }

  // Every maximum body gives one KL cut per root set R(S) + X, where X is any
  // set of interior nodes with |R(S)| + |X| <= l.
  std::vector<KlResult> results;
  std::vector<std::vector<int> > bodyRoots(bestCombos.size());
  for (size_t r = 0; r < bestCombos.size(); ++r) {
    KlResult base;
    std::vector<int> freeNodes;
    for (size_t t = 0; t < bestCombos[r].size(); ++t) {
      const KlComp& c = comps[bestCombos[r][t]];
      base.V.insert(base.V.end(), c.V, c.V + c.nV);
      base.U.insert(base.U.end(), c.U, c.U + c.nU);
      freeNodes.insert(freeNodes.end(), reachPool.begin() + c.iBeg,
                       reachPool.begin() + c.iEnd);
    }
    std::sort(base.V.begin(), base.V.end());
    std::sort(base.U.begin(), base.U.end());
    std::sort(freeNodes.begin(), freeNodes.end());
    bodyRoots[r] = base.V;
    base.body = (int)r;
    int nExtra = std::min(l - (int)base.V.size(), (int)freeNodes.size());
    // enumerate the subsets X of freeNodes with |X| <= nExtra
    std::vector<int> pick;
    for (;;) {
      KlResult res = base;
      for (size_t t = 0; t < pick.size(); ++t) res.V.push_back(freeNodes[pick[t]]);
      std::sort(res.V.begin(), res.V.end());
      results.push_back(res);
      // next subset in lexicographic order of index lists
      if ((int)pick.size() < nExtra) {
        pick.push_back(pick.empty() ? 0 : pick.back() + 1);
        if (pick.back() < (int)freeNodes.size()) continue;
        pick.pop_back();
      }
      while (!pick.empty() && pick.back() + 1 >= (int)freeNodes.size())
        pick.pop_back();
      if (pick.empty()) break;
      ++pick.back();
    }
  }
  std::sort(results.begin(), results.end());
  abctime clkMax = Abc_Clock();
  if (fVerbose) {
    printf("[lsv_kl_flex] max size = %d, maximum bodies = %d, maximum KL cuts = %d\n",
           best, (int)bestCombos.size(), (int)results.size());
    Abc_PrintTime(1, "[lsv_kl_flex] maximum    ", clkMax - clkEnum);
    fflush(stdout);
  }

  // The flexibility is computed once per body, with V = R(S). The other roots
  // X only feed nodes of S, so once R(S) is forced their values cannot reach
  // any PO: (u, c) is in Flex(U, R(S) + X) iff (u, c restricted to R(S)) is in
  // Flex(U, R(S)).
  std::vector<std::vector<uint64_t> > bodyMasks(bestCombos.size());
  std::vector<uint64_t> masks;
  for (size_t r = 0; r < results.size(); ++r) {
    const KlResult& res = results[r];
    const std::vector<int>& R = bodyRoots[res.body];
    std::vector<uint64_t>& rMasks = bodyMasks[res.body];
    if (rMasks.empty()) ComputeFlex(R, res.U, rMasks);
    int m = (int)res.V.size(), mR = (int)R.size();
    // cR[c] = the value of the required roots when the roots of V are set to c
    int cR[1 << LSV_KL_MAX_L];
    for (int c = 0; c < (1 << m); ++c) {
      int v = 0;
      for (int j = 0, i = 0; j < m; ++j) {
        if (i < mR && res.V[j] == R[i]) {
          v |= ((c >> (m - 1 - j)) & 1) << (mR - 1 - i);
          ++i;
        }
      }
      cR[c] = v;
    }
    masks.assign(rMasks.size(), 0);
    for (size_t u = 0; u < rMasks.size(); ++u)
      for (int c = 0; c < (1 << m); ++c)
        if ((rMasks[u] >> cR[c]) & 1) masks[u] |= 1ull << c;
    printf("%d", res.V[0]);
    for (size_t j = 1; j < res.V.size(); ++j) printf(" %d", res.V[j]);
    printf(":");
    for (size_t i = 0; i < res.U.size(); ++i) printf(" %d", res.U[i]);
    printf(":");
    for (size_t u = 0; u < masks.size(); ++u)
      printf(" %llX", (unsigned long long)masks[u]);
    printf("\n");
  }
  abctime clkFlex = Abc_Clock();

  if (fVerbose) {
    printf("[lsv_kl_flex] flexibility: %d bodies (%d by exhaustive simulation),"
           " %d SAT calls (%d UNSAT)\n",
           nFlex, nFlexExact, nSatCalls, nSatUnsat);
    Abc_PrintTime(1, "[lsv_kl_flex] SAT        ", timeSat);
    Abc_PrintTime(1, "[lsv_kl_flex] flexibility", clkFlex - clkMax);
    fflush(stdout);
  }
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l, nExhaustPis = LSV_KL_EXHAUSTIVE_PIS, fVerbose = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "Evh")) != EOF) {
    switch (c) {
      case 'E':
        if (globalUtilOptind >= argc) {
          Abc_Print(-1, "Command line switch \"-E\" should be followed by an integer.\n");
          goto usage;
        }
        nExhaustPis = atoi(argv[globalUtilOptind++]);
        if (nExhaustPis < 0 || nExhaustPis > 24) goto usage;
        break;
      case 'v':
        fVerbose ^= 1;
        break;
      case 'h':
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) {
    Abc_Print(-1, "Expecting exactly two arguments <k> <l>.\n");
    goto usage;
  }
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > LSV_CUT_MAX_K) {
    Abc_Print(-1, "<k> should be between 1 and %d.\n", LSV_CUT_MAX_K);
    goto usage;
  }
  if (l < 1 || l > LSV_KL_MAX_L) {
    Abc_Print(-1, "<l> should be between 1 and %d.\n", LSV_KL_MAX_L);
    goto usage;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG. Run \"strash\" first.\n");
    return 1;
  }
  {
    KlMan man(pNtk, k, l, nExhaustPis, fVerbose);
    man.Run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-E num] [-vh] <k> <l>\n");
  Abc_Print(-2,
            "\t        prints the flexibility of every maximum KL cut with at most"
            " k leaves and l roots\n");
  Abc_Print(-2, "\t<k>   : the maximum number of leaves, between 1 and %d\n",
            LSV_CUT_MAX_K);
  Abc_Print(-2, "\t<l>   : the maximum number of roots, between 1 and %d\n",
            LSV_KL_MAX_L);
  Abc_Print(-2,
            "\t-E    : use exhaustive simulation instead of SAT when the miter"
            " has at most this many PIs [default = %d]\n",
            LSV_KL_EXHAUSTIVE_PIS);
  Abc_Print(-2, "\t-v    : print statistics [default = %s]\n",
            fVerbose ? "yes" : "no");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
