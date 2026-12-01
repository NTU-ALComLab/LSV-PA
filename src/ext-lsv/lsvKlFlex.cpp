// ---------------------------------------------------------------------------
// LSV PA2: lsv_kl_flex <k> <l>
//
// Enumerates the maximum-size KL cuts (U, V) of a strashed AIG and prints the
// flexibility Flex(U, V) of each of them.  The interior I(U, V) is the set of
// nodes visited by a traversal from V that stops at U, minus V and U (spec,
// Step 1).  Flexibility is decided by random simulation (witnesses), a small
// truth-table window (impossible leaf values) and SAT (ABC's CaDiCaL wrapper,
// incremental with assumptions) for everything else, so it is exact.
//
// Terminology used in this file.
//   region R      : the nodes inside a KL cut, R = V u I(U, V).
//   leaves U(R)   : fanins(R) \ R.
//   outputs Out(R): nodes of R that have a fanout outside R, drive a PO, or
//                   have no fanout at all.
// A pair (U, V) is a KL cut iff R = V u I is a set of AND nodes with
//   U = U(R), |U| <= k, Out(R) <= V <= R, |V| <= l, and every leaf u has a
//   path to a PI that avoids U \ {u} (K3).
// So every KL cut is a "valid region" plus a choice of V, the size of the cut
// is |R|, and all choices of V for one region have the same size.  Moreover
// forcing the nodes of V \ Out(R) is never observable (all their fanouts stay
// inside R, whose only exits are the forced outputs), so Flex(U, V) is the
// cylinder extension of Flex(U, Out(R)).
//
// Search.  A region is the union of the cones of its tops (nodes of R with no
// fanout in R); the cone of a top t is the set of nodes reached from t before
// the leaves, and its leaves form a minimal cut of t.  Regions are generated
// by choosing tops (with one minimal cut each) in strictly decreasing
// (cone size, node id, cut) order, with branch and bound on the size.  Two
// exact pruning rules keep the search small:
//   * K3 is monotone: adding leaves never repairs it.
//   * every node x of R that is not an output has all its fanout paths
//     blocked by Out(R), i.e. Out(R) contains a minimal reverse (fanout) cut
//     of x of size <= l.  A partial region whose pending nodes cannot be
//     covered this way by <= l outputs that include all tops is dropped.
// ---------------------------------------------------------------------------

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#ifndef KL_USE_CADICAL
#define KL_USE_CADICAL 1
#endif
#if KL_USE_CADICAL
#include "sat/cadical/ccadical.h"
#include "sat/cadical/cadicalSolver.h"
#else
#include "sat/bsat/satSolver.h"
#endif

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace {

const int KL_KMAX = 6;  // maximum number of leaves
const int KL_LMAX = 6;  // maximum number of roots
// work limit of one output-cover feasibility check (it only prunes, so
// giving up early is always safe)
const long KL_COVER_BUDGET = 20000;

// SAT solver used for the flexibility queries.  Both return 1 (SAT),
// -1 (UNSAT) or 0 (undetermined; never happens since no limits are set).
#if KL_USE_CADICAL
typedef cadical_solver KlSat;
inline KlSat* KlSatNew(int nVars) {
  KlSat* s = cadical_solver_new();
  // congruence closure only speeds up preprocessing; its gate extraction in
  // the bundled CaDiCaL leaks a few bytes, so it is switched off
  ccadical_set_option((CCaDiCaL*)s->p, "congruence", 0);
  cadical_solver_setnvars(s, nVars);
  return s;
}
inline void KlSatDelete(KlSat* s) { cadical_solver_delete(s); }
inline int KlSatAdd(KlSat* s, int* b, int* e) { return cadical_solver_addclause(s, b, e); }
inline int KlSatSolve(KlSat* s, int* b, int* e) { return cadical_solver_solve(s, b, e, 0, 0, 0, 0); }
inline int KlSatValue(KlSat* s, int v) { return cadical_solver_get_var_value(s, v); }
#else
typedef sat_solver KlSat;
inline KlSat* KlSatNew(int nVars) {
  KlSat* s = sat_solver_new();
  sat_solver_setnvars(s, nVars);
  return s;
}
inline void KlSatDelete(KlSat* s) { sat_solver_delete(s); }
inline int KlSatAdd(KlSat* s, int* b, int* e) { return sat_solver_addclause(s, b, e); }
inline int KlSatSolve(KlSat* s, int* b, int* e) {
  int r = sat_solver_solve(s, b, e, 0, 0, 0, 0);
  return r == l_True ? 1 : (r == l_False ? -1 : 0);
}
inline int KlSatValue(KlSat* s, int v) { return sat_solver_var_value(s, v); }
#endif

// ----------------------------------------------------------------------------
// Network snapshot (object ids of the ABC network are kept as they are)
// ----------------------------------------------------------------------------
struct KlNet {
  int nObjs = 0;
  int constId = -1;
  std::vector<char> type;  // 0 = other / const, 1 = CI, 2 = AND
  std::vector<int> f0, f1;
  std::vector<char> c0, c1;
  std::vector<int> foBeg, foList;  // fanouts among AND nodes (CSR)
  std::vector<int> poRef;          // number of COs driven by the node
  std::vector<int> topo;           // AND nodes, fanins before fanouts
  std::vector<int> cis;            // CI ids in order
  std::vector<int> coDrv;          // CO driver ids in order
  std::vector<char> coCompl;
};

void KlBuildNet(Abc_Ntk_t* pNtk, KlNet& N) {
  N.nObjs = Abc_NtkObjNumMax(pNtk);
  N.type.assign(N.nObjs, 0);
  N.f0.assign(N.nObjs, -1);
  N.f1.assign(N.nObjs, -1);
  N.c0.assign(N.nObjs, 0);
  N.c1.assign(N.nObjs, 0);
  N.poRef.assign(N.nObjs, 0);
  N.constId = Abc_ObjId(Abc_AigConst1(pNtk));
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    N.type[Abc_ObjId(pObj)] = 1;
    N.cis.push_back(Abc_ObjId(pObj));
  }
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    N.type[id] = 2;
    N.f0[id] = Abc_ObjFaninId0(pObj);
    N.f1[id] = Abc_ObjFaninId1(pObj);
    N.c0[id] = (char)Abc_ObjFaninC0(pObj);
    N.c1[id] = (char)Abc_ObjFaninC1(pObj);
  }
  Abc_NtkForEachCo(pNtk, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    N.poRef[d]++;
    N.coDrv.push_back(d);
    N.coCompl.push_back((char)Abc_ObjFaninC0(pObj));
  }
  std::vector<int> cnt(N.nObjs, 0);
  for (int id = 0; id < N.nObjs; ++id)
    if (N.type[id] == 2) {
      cnt[N.f0[id]]++;
      cnt[N.f1[id]]++;
    }
  N.foBeg.assign(N.nObjs + 1, 0);
  for (int id = 0; id < N.nObjs; ++id) N.foBeg[id + 1] = N.foBeg[id] + cnt[id];
  N.foList.assign(N.foBeg[N.nObjs], 0);
  std::vector<int> pos(N.foBeg.begin(), N.foBeg.end() - 1);
  for (int id = 0; id < N.nObjs; ++id)
    if (N.type[id] == 2) {
      N.foList[pos[N.f0[id]]++] = id;
      N.foList[pos[N.f1[id]]++] = id;
    }
  // Topological order of the AND nodes (iterative DFS; does not touch the
  // traversal ids of the ABC network).
  std::vector<char> st(N.nObjs, 0);
  std::vector<int> stack;
  for (int id = 0; id < N.nObjs; ++id) {
    if (N.type[id] != 2 || st[id]) continue;
    stack.push_back(id);
    while (!stack.empty()) {
      int x = stack.back();
      if (st[x] == 0) {
        st[x] = 1;
        if (N.type[N.f0[x]] == 2 && !st[N.f0[x]]) stack.push_back(N.f0[x]);
        if (N.type[N.f1[x]] == 2 && !st[N.f1[x]]) stack.push_back(N.f1[x]);
      } else {
        stack.pop_back();
        if (st[x] == 1) {
          st[x] = 2;
          N.topo.push_back(x);
        }
      }
    }
  }
}

// ----------------------------------------------------------------------------
// Small sorted node sets (cuts and reverse cuts)
// ----------------------------------------------------------------------------
struct KlSet {
  uint64_t sign;
  int n;
  int v[KL_KMAX > KL_LMAX ? KL_KMAX : KL_LMAX];
};

inline uint64_t KlSig(int id) { return (uint64_t)1 << (id & 63); }

// r = a u b (sorted); false if the union has more than lim elements.
inline bool KlMerge(const KlSet& a, const KlSet& b, int lim, KlSet& r) {
  int i = 0, j = 0, n = 0;
  while (i < a.n && j < b.n) {
    if (n == lim) return false;
    if (a.v[i] == b.v[j]) {
      r.v[n++] = a.v[i];
      ++i;
      ++j;
    } else if (a.v[i] < b.v[j]) {
      r.v[n++] = a.v[i++];
    } else {
      r.v[n++] = b.v[j++];
    }
  }
  while (i < a.n) {
    if (n == lim) return false;
    r.v[n++] = a.v[i++];
  }
  while (j < b.n) {
    if (n == lim) return false;
    r.v[n++] = b.v[j++];
  }
  r.n = n;
  r.sign = a.sign | b.sign;
  return true;
}

inline bool KlSubset(const KlSet& s, const KlSet& b) {
  if (s.n > b.n || (s.sign & ~b.sign)) return false;
  int j = 0;
  for (int i = 0; i < s.n; ++i) {
    while (j < b.n && b.v[j] < s.v[i]) ++j;
    if (j == b.n || b.v[j] != s.v[i]) return false;
    ++j;
  }
  return true;
}

// Insert c into a list of minimal sets (drop c if dominated, remove the sets
// that c dominates).
void KlAddMinimal(std::vector<KlSet>& list, const KlSet& c) {
  for (const KlSet& e : list)
    if (KlSubset(e, c)) return;
  size_t w = 0;
  for (size_t r = 0; r < list.size(); ++r)
    if (!KlSubset(c, list[r])) list[w++] = list[r];
  list.resize(w);
  list.push_back(c);
}

KlSet KlSingleton(int id) {
  KlSet s;
  s.n = 1;
  s.v[0] = id;
  s.sign = KlSig(id);
  return s;
}

// ----------------------------------------------------------------------------
// The enumerator
// ----------------------------------------------------------------------------
struct KlCut {
  int node;     // the top
  int n;        // number of leaves
  int leaf[KL_KMAX];
  int q;        // cone size (nodes reached from the top before the leaves)
  int coneBeg;  // offset into coneNodes_
};

struct KlRegion {
  std::vector<int> nodes;   // sorted
  std::vector<int> leaves;  // sorted
  std::vector<int> outs;    // sorted
  bool operator<(const KlRegion& o) const {
    if (nodes != o.nodes) return nodes < o.nodes;
    return leaves < o.leaves;
  }
  bool operator==(const KlRegion& o) const {
    return nodes == o.nodes && leaves == o.leaves;
  }
};

class KlEnum {
 public:
  // fAll: keep every KL cut instead of only the maximum ones (no bounding)
  KlEnum(const KlNet& N, int k, int l, bool fAll = false)
      : N_(N), k_(k), l_(l), fAll_(fAll) {}

  void Run();
  int best() const { return best_; }
  const std::vector<KlRegion>& regions() const { return regions_; }

  long nFullCuts = 0, nUsefulCuts = 0, nStates = 0, nRcuts = 0;
  int fVerbose = 0;
  double tCuts = 0, tRcuts = 0, tUseful = 0, tSearch = 0;

 private:
  const KlNet& N_;
  int k_, l_;
  bool fAll_;

  std::vector<KlCut> cuts_;                // useful cuts, index = rank
  std::vector<int> coneNodes_;             // cones of the useful cuts
  std::vector<std::vector<int>> leafIdx_;  // node -> ranks containing it
  std::vector<std::vector<int>> sizeIdx_;  // #leaves -> ranks
  std::vector<std::vector<KlSet>> rcuts_;  // minimal reverse cuts (<= l)
  // reach_[o]: sorted nodes lying in the cone of some minimal cut of o with
  // at most k leaves (o itself included)
  std::vector<std::vector<int>> reach_;

  // search state
  std::vector<int> cntR_, cntU_, isTop_;
  std::vector<int> regionList_;  // nodes of R
  std::vector<int> leaves_;      // U
  std::vector<int> tops_;        // ranks of the chosen cuts
  std::vector<int> stamp_, leafMark_, candStamp_;
  int stampVal_ = 0, candStampVal_ = 0;
  std::vector<int> escStack_, escBlock_, reachTmp_;
  int nDone_ = 0;
  long coverBudget_ = 0;
  std::vector<int> domQueue_;
  int lb0_ = 0;
  size_t maxPer_ = 0;

  int best_ = 0;
  std::vector<KlRegion> regions_;

  void ForwardCuts(bool fUseful);
  void EnumerateReverseCuts();
  bool InReach(int o, int x) const {
    const std::vector<int>& r = reach_[o];
    return std::binary_search(r.begin(), r.end(), x);
  }
  bool Escapes(int u, const int* blockers, int nb);
  bool LeavesOk(const int* lv, int n);
  bool Covered(int x, const int* O, int nO) const;
  bool CoverRec(const std::vector<int>& P, const int* O, int nO);
  int DomSize(const std::vector<int>& U);
  void Dfs(int lastRank);
  void Record(const std::vector<int>& pend);
  int NextStamp() {
    if (++stampVal_ == 0x7fffffff) {
      std::fill(stamp_.begin(), stamp_.end(), 0);
      std::fill(leafMark_.begin(), leafMark_.end(), 0);
      stampVal_ = 1;
    }
    return stampVal_;
  }
};

// Forward cuts: all minimal cuts with at most k leaves of every AND node.
// Pass 1 (fUseful = 0) records reach_ (union of the cones of every node).
// Pass 2 (fUseful = 1) keeps only the useful cuts (K3 holds for the cut alone
// and the pending nodes of the cone can be covered by at most l outputs),
// stores their cones and sorts them.
void KlEnum::ForwardCuts(bool fUseful) {
  const int nObjs = N_.nObjs;
  std::vector<std::vector<KlSet>> full(nObjs);
  std::vector<int> fanoutsLeft(nObjs, 0);
  for (int id : N_.topo) {
    fanoutsLeft[id] = N_.foBeg[id + 1] - N_.foBeg[id];
  }
  std::vector<KlSet> tmp, opts[2];
  std::vector<int> stack, cone, pend;
  std::vector<KlCut> raw;
  std::vector<int> rawCone;
  for (int t : N_.topo) {
    tmp.clear();
    int fa[2] = {N_.f0[t], N_.f1[t]};
    for (int s = 0; s < 2; ++s) {
      int f = fa[s];
      opts[s].clear();
      if (N_.type[f] == 2) opts[s] = full[f];
      if (N_.type[f] == 0) {
        // constant fanin (strash never produces one): contributes no leaf
        KlSet e;
        e.n = 0;
        e.sign = 0;
        opts[s].push_back(e);
      } else {
        opts[s].push_back(KlSingleton(f));
      }
    }
    for (const KlSet& a : opts[0])
      for (const KlSet& b : opts[1]) {
        if (__builtin_popcountll(a.sign | b.sign) > k_) continue;
        KlSet r;
        if (!KlMerge(a, b, k_, r)) continue;
        if (r.n == 0) continue;
        KlAddMinimal(tmp, r);
      }
    full[t] = tmp;
    if (!fUseful) nFullCuts += (long)tmp.size();
    if (fVerbose && (++nDone_ % 2000) == 0)
      fprintf(stderr, "[lsv_kl_flex]   pass%d: %d nodes, %ld cuts, max/node %zu\n",
              (int)fUseful + 1, nDone_, nFullCuts, maxPer_ = std::max(maxPer_, tmp.size()));
    else maxPer_ = std::max(maxPer_, tmp.size());
    // release the cut lists of fanins whose fanouts are all processed
    for (int s = 0; s < 2; ++s)
      if (N_.type[fa[s]] == 2 && --fanoutsLeft[fa[s]] == 0)
        std::vector<KlSet>().swap(full[fa[s]]);

    // cones of the cuts of t
    if (!fUseful) reachTmp_.assign(1, t);
    for (const KlSet& c : tmp) {
      int S = NextStamp();
      for (int j = 0; j < c.n; ++j) leafMark_[c.v[j]] = S;
      cone.clear();
      stack.clear();
      stack.push_back(t);
      stamp_[t] = S;
      while (!stack.empty()) {
        int x = stack.back();
        stack.pop_back();
        cone.push_back(x);
        int fs[2] = {N_.f0[x], N_.f1[x]};
        for (int f : fs)
          if (N_.type[f] == 2 && leafMark_[f] != S && stamp_[f] != S) {
            stamp_[f] = S;
            stack.push_back(f);
          }
      }
      if (!fUseful) {
        reachTmp_.insert(reachTmp_.end(), cone.begin(), cone.end());
        continue;
      }
      pend.clear();
      for (int x : cone) {
        if (x == t) continue;
        bool ext = N_.poRef[x] > 0;
        for (int o = N_.foBeg[x]; o < N_.foBeg[x + 1] && !ext; ++o)
          if (stamp_[N_.foList[o]] != S) ext = true;
        if (ext) pend.push_back(x);
      }
      int O[KL_LMAX];
      O[0] = t;
      coverBudget_ = KL_COVER_BUDGET;
      if (!CoverRec(pend, O, 1)) continue;
      if (!LeavesOk(c.v, c.n)) continue;
      // the cone alone is a valid region: a lower bound for the search
      if (1 + (int)pend.size() <= l_) lb0_ = std::max(lb0_, (int)cone.size());
      KlCut kc;
      kc.node = t;
      kc.n = c.n;
      for (int j = 0; j < c.n; ++j) kc.leaf[j] = c.v[j];
      kc.q = (int)cone.size();
      kc.coneBeg = (int)rawCone.size();
      rawCone.insert(rawCone.end(), cone.begin(), cone.end());
      raw.push_back(kc);
    }
    if (!fUseful) {
      std::sort(reachTmp_.begin(), reachTmp_.end());
      reachTmp_.erase(std::unique(reachTmp_.begin(), reachTmp_.end()), reachTmp_.end());
      reach_[t] = reachTmp_;
    }
    if (fanoutsLeft[t] == 0) std::vector<KlSet>().swap(full[t]);
  }
  if (!fUseful) return;
  // rank order: cone size descending, then node id, then leaves
  std::vector<int> order(raw.size());
  for (size_t i = 0; i < raw.size(); ++i) order[i] = (int)i;
  std::sort(order.begin(), order.end(), [&](int a, int b) {
    const KlCut& x = raw[a];
    const KlCut& y = raw[b];
    if (x.q != y.q) return x.q > y.q;
    if (x.node != y.node) return x.node < y.node;
    return std::lexicographical_compare(x.leaf, x.leaf + x.n, y.leaf,
                                        y.leaf + y.n);
  });
  cuts_.clear();
  coneNodes_.clear();
  for (int r : order) {
    KlCut kc = raw[r];
    int beg = kc.coneBeg;
    kc.coneBeg = (int)coneNodes_.size();
    coneNodes_.insert(coneNodes_.end(), rawCone.begin() + beg,
                      rawCone.begin() + beg + kc.q);
    cuts_.push_back(kc);
  }
  nUsefulCuts = (long)cuts_.size();
  leafIdx_.assign(nObjs, std::vector<int>());
  sizeIdx_.assign(k_ + 1, std::vector<int>());
  for (size_t r = 0; r < cuts_.size(); ++r) {
    for (int j = 0; j < cuts_[r].n; ++j)
      leafIdx_[cuts_[r].leaf[j]].push_back((int)r);
    sizeIdx_[cuts_[r].n].push_back((int)r);
  }
}

// Reverse cuts: minimal sets F of AND nodes, |F| <= l, x not in F, such that
// every fanout path from x to a PO or to a node without fanouts meets F.
void KlEnum::EnumerateReverseCuts() {
  rcuts_.assign(N_.nObjs, std::vector<KlSet>());
  std::vector<KlSet> acc, nxt, opt;
  for (int i = (int)N_.topo.size() - 1; i >= 0; --i) {
    int x = N_.topo[i];
    if (N_.poRef[x] > 0 || N_.foBeg[x] == N_.foBeg[x + 1]) continue;
    bool first = true;
    acc.clear();
    for (int o = N_.foBeg[x]; o < N_.foBeg[x + 1]; ++o) {
      int f = N_.foList[o];
      // an output o covering x reaches x inside the region, so x lies in a
      // k-cone of o; other reverse cuts can never be used for x
      opt.clear();
      for (const KlSet& F : rcuts_[f]) {
        bool ok = true;
        for (int j = 0; j < F.n && ok; ++j) ok = InReach(F.v[j], x);
        if (ok) opt.push_back(F);
      }
      if (InReach(f, x)) opt.push_back(KlSingleton(f));
      if (first) {
        for (const KlSet& s : opt) KlAddMinimal(acc, s);
        first = false;
      } else {
        nxt.clear();
        for (const KlSet& a : acc)
          for (const KlSet& b : opt) {
            KlSet r;
            if (!KlMerge(a, b, l_, r)) continue;
            KlAddMinimal(nxt, r);
          }
        acc.swap(nxt);
      }
      if (acc.empty()) break;
    }
    rcuts_[x] = acc;
    nRcuts += (long)acc.size();
  }
}

// K3 for one leaf: u is a CI, or a fanin path from u reaches a CI without
// meeting another leaf.
bool KlEnum::Escapes(int u, const int* blockers, int nb) {
  if (N_.type[u] == 1) return true;
  int S = NextStamp();
  for (int i = 0; i < nb; ++i) stamp_[blockers[i]] = S;
  escStack_.clear();
  escStack_.push_back(u);
  stamp_[u] = S;
  while (!escStack_.empty()) {
    int x = escStack_.back();
    escStack_.pop_back();
    if (N_.type[x] != 2) continue;
    int fs[2] = {N_.f0[x], N_.f1[x]};
    for (int f : fs) {
      if (stamp_[f] == S) continue;
      if (N_.type[f] == 1) return true;
      stamp_[f] = S;
      if (N_.type[f] == 2) escStack_.push_back(f);
    }
  }
  return false;
}

bool KlEnum::LeavesOk(const int* lv, int n) {
  int bl[KL_KMAX];
  for (int i = 0; i < n; ++i) {
    int nb = 0;
    for (int j = 0; j < n; ++j)
      if (j != i) bl[nb++] = lv[j];
    if (!Escapes(lv[i], bl, nb)) return false;
  }
  return true;
}

bool KlEnum::Covered(int x, const int* O, int nO) const {
  for (int i = 0; i < nO; ++i)
    if (O[i] == x) return true;
  for (const KlSet& F : rcuts_[x]) {
    if (F.n > nO) continue;
    bool all = true;
    for (int j = 0; j < F.n && all; ++j) {
      bool in = false;
      for (int i = 0; i < nO; ++i)
        if (O[i] == F.v[j]) {
          in = true;
          break;
        }
      all = in;
    }
    if (all) return true;
  }
  return false;
}

// Is there an output set O' >= O with |O'| <= l such that every x in P is in
// O' or has a reverse cut inside O'?
bool KlEnum::CoverRec(const std::vector<int>& P, const int* O, int nO) {
  // the check only prunes: when its budget is spent, answer "feasible"
  if (--coverBudget_ < 0) return true;
  int xBest = -1;
  size_t nBest = 0;
  for (int x : P) {
    if (Covered(x, O, nO)) continue;
    if (nO >= l_) return false;
    if (xBest < 0 || rcuts_[x].size() < nBest) {
      xBest = x;
      nBest = rcuts_[x].size();
      if (nBest == 0) break;
    }
  }
  if (xBest < 0) return true;
  {
    int x = xBest;
    int O2[KL_LMAX];
    // x itself is an output
    for (int i = 0; i < nO; ++i) O2[i] = O[i];
    O2[nO] = x;
    if (CoverRec(P, O2, nO + 1)) return true;
    // a reverse cut of x lies inside the outputs
    for (const KlSet& F : rcuts_[x]) {
      int n2 = nO;
      for (int i = 0; i < nO; ++i) O2[i] = O[i];
      bool ok = true;
      for (int j = 0; j < F.n && ok; ++j) {
        bool in = false;
        for (int i = 0; i < n2; ++i)
          if (O2[i] == F.v[j]) {
            in = true;
            break;
          }
        if (in) continue;
        if (n2 >= l_) ok = false;
        else O2[n2++] = F.v[j];
      }
      if (ok && CoverRec(P, O2, n2)) return true;
    }
    return false;
  }
}

void KlEnum::Record(const std::vector<int>& pend) {
  int size = (int)regionList_.size();
  if (!fAll_) {
    if (size < best_) return;
    if (size > best_) {
      best_ = size;
      regions_.clear();
    }
  }
  KlRegion reg;
  reg.nodes = regionList_;
  std::sort(reg.nodes.begin(), reg.nodes.end());
  reg.leaves = leaves_;
  std::sort(reg.leaves.begin(), reg.leaves.end());
  reg.outs = pend;
  for (int r : tops_) reg.outs.push_back(cuts_[r].node);
  std::sort(reg.outs.begin(), reg.outs.end());
  regions_.push_back(reg);
}

// Number of AND nodes dominated by U (every fanin path to a CI meets U);
// every region whose leaves are inside U lies in this set.
int KlEnum::DomSize(const std::vector<int>& U) {
  int S = NextStamp();
  domQueue_.clear();
  for (int u : U) {
    stamp_[u] = S;
    domQueue_.push_back(u);
  }
  int cnt = 0;
  for (size_t h = 0; h < domQueue_.size(); ++h) {
    int x = domQueue_[h];
    for (int o = N_.foBeg[x]; o < N_.foBeg[x + 1]; ++o) {
      int y = N_.foList[o];
      if (stamp_[y] == S) continue;
      if (stamp_[N_.f0[y]] != S || stamp_[N_.f1[y]] != S) continue;
      stamp_[y] = S;
      ++cnt;
      domQueue_.push_back(y);
    }
  }
  return cnt;
}

// Sum of the n largest values of vals[] together with `extra` repeated n times.
static int KlTopSum(const int* vals, int nv, int extra, int n) {
  int top[KL_LMAX + 1];
  int m = 0;
  auto ins = [&](int v) {
    if (m < n) {
      top[m++] = v;
    } else if (n > 0 && v > top[m - 1]) {
      top[m - 1] = v;
    } else {
      return;
    }
    for (int i = m - 1; i > 0 && top[i] > top[i - 1]; --i) std::swap(top[i], top[i - 1]);
  };
  for (int i = 0; i < nv; ++i) ins(vals[i]);
  for (int i = 0; i < n; ++i) ins(extra);
  int s = 0;
  for (int i = 0; i < m; ++i) s += top[i];
  return s;
}

void KlEnum::Dfs(int lastRank) {
  ++nStates;
  // pending nodes: non-top region nodes with a fanout outside R or a PO;
  // m0 of them have no reverse cut and therefore stay outputs for good
  std::vector<int> pend;
  int m0 = 0;
  for (int x : regionList_) {
    if (isTop_[x]) continue;
    bool ext = N_.poRef[x] > 0;
    for (int o = N_.foBeg[x]; o < N_.foBeg[x + 1] && !ext; ++o)
      if (!cntR_[N_.foList[o]]) ext = true;
    if (ext) {
      pend.push_back(x);
      if (rcuts_[x].empty()) ++m0;
    }
  }
  int nTops = (int)tops_.size();
  if (nTops + m0 > l_) return;
  int O[KL_LMAX];
  for (int i = 0; i < nTops; ++i) O[i] = cuts_[tops_[i]].node;
  coverBudget_ = KL_COVER_BUDGET;
  if (!CoverRec(pend, O, nTops)) return;
  if (nTops + (int)pend.size() <= l_) Record(pend);

  const int r = l_ - nTops - m0;  // tops that may still be added
  if (r <= 0) return;
  const int sizeR = (int)regionList_.size();
  const int nU = (int)leaves_.size();
  // no leaf can be added any more: the final region lies in D(U)
  if (!fAll_ && nU == k_ && DomSize(leaves_) < best_) return;

  // Candidates: (a) cuts sharing a leaf with U, (b) cuts small enough to be
  // leaf-disjoint from U.  Every later top is one of them (if it is
  // compatible with the final state it is compatible with this one), and its
  // contribution is at most its current number of new nodes `add`.  Items not
  // gathered because of the bound have add <= q <= qCut.
  std::vector<int> cRank, cAdd;
  int qCut = 0;
  int cs = ++candStampVal_;
  for (int pass = 0; pass < 2; ++pass) {
    int nLists = pass == 0 ? nU : (k_ - nU);
    for (int li = 0; li < nLists; ++li) {
      const std::vector<int>& lst =
          pass == 0 ? leafIdx_[leaves_[li]] : sizeIdx_[li + 1];
      auto it = std::upper_bound(lst.begin(), lst.end(), lastRank);
      for (; it != lst.end(); ++it) {
        int rk = *it;
        const KlCut& c = cuts_[rk];
        if (sizeR + r * c.q < best_) {
          qCut = std::max(qCut, c.q);
          break;
        }
        if (candStamp_[rk] == cs) continue;
        candStamp_[rk] = cs;
        // compatibility with the current region
        if (cntR_[c.node]) continue;
        int nNew = 0;
        bool ok = true;
        for (int j = 0; j < c.n && ok; ++j) {
          int u = c.leaf[j];
          if (cntR_[u]) ok = false;
          else if (!cntU_[u] && ++nNew + nU > k_) ok = false;
        }
        if (!ok) continue;
        const int* cn = &coneNodes_[c.coneBeg];
        int add = 0;
        for (int z = 0; z < c.q && ok; ++z) {
          int x = cn[z];
          if (cntU_[x] || isTop_[x]) ok = false;
          else if (!cntR_[x]) ++add;
        }
        if (!ok) continue;
        cRank.push_back(rk);
        cAdd.push_back(add);
      }
    }
  }
  const int nc = (int)cRank.size();
  if (nc == 0) return;
  if (!fAll_ && sizeR + KlTopSum(cAdd.data(), nc, qCut, r) < best_) return;
  // process in rank order; suffix bound for the tops after the current one
  std::vector<int> idx(nc);
  for (int i = 0; i < nc; ++i) idx[i] = i;
  std::sort(idx.begin(), idx.end(), [&](int a, int b) { return cRank[a] < cRank[b]; });
  std::vector<int> sortedAdd(nc);
  for (int i = 0; i < nc; ++i) sortedAdd[i] = cAdd[idx[i]];
  for (int ii = 0; ii < nc; ++ii) {
    const int rk = cRank[idx[ii]];
    const int add = cAdd[idx[ii]];
    const KlCut& c = cuts_[rk];
    if (!fAll_ && r > 1) {
      int rest = KlTopSum(sortedAdd.data() + ii + 1, nc - ii - 1, qCut, r - 1);
      if (sizeR + add + rest < best_) continue;
    } else if (!fAll_ && sizeR + add < best_) {
      continue;
    }
    // apply
    const int* cn = &coneNodes_[c.coneBeg];
    int nNew = 0;
    for (int z = 0; z < c.q; ++z)
      if (cntR_[cn[z]]++ == 0) regionList_.push_back(cn[z]);
    for (int j = 0; j < c.n; ++j)
      if (cntU_[c.leaf[j]]++ == 0) {
        leaves_.push_back(c.leaf[j]);
        ++nNew;
      }
    isTop_[c.node]++;
    tops_.push_back(rk);
    if (nNew == 0 || LeavesOk(leaves_.data(), (int)leaves_.size())) Dfs(rk);
    // undo
    tops_.pop_back();
    isTop_[c.node]--;
    for (int j = 0; j < c.n; ++j) cntU_[c.leaf[j]]--;
    leaves_.resize(nU);
    for (int z = 0; z < c.q; ++z) cntR_[cn[z]]--;
    regionList_.resize(sizeR);
  }
}

void KlEnum::Run() {
  const int nObjs = N_.nObjs;
  stamp_.assign(nObjs, 0);
  leafMark_.assign(nObjs, 0);
  reach_.assign(nObjs, std::vector<int>());
  rcuts_.assign(nObjs, std::vector<KlSet>());
  abctime clk = Abc_Clock();
  ForwardCuts(false);
  tCuts = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
  if (fVerbose) fprintf(stderr, "[lsv_kl_flex] pass1 done %.2fs cuts=%ld maxPerNode=%zu\n", tCuts, nFullCuts, maxPer_);
  clk = Abc_Clock();
  EnumerateReverseCuts();
  tRcuts = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
  if (fVerbose) fprintf(stderr, "[lsv_kl_flex] rcuts done %.2fs rcuts=%ld\n", tRcuts, nRcuts);
  nDone_ = 0;
  clk = Abc_Clock();
  ForwardCuts(true);
  std::vector<std::vector<int>>().swap(reach_);
  tUseful = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
  if (fVerbose) fprintf(stderr, "[lsv_kl_flex] pass2 done %.2fs useful=%ld lb0=%d\n", tUseful, nUsefulCuts, lb0_);
  clk = Abc_Clock();
  cntR_.assign(nObjs, 0);
  cntU_.assign(nObjs, 0);
  isTop_.assign(nObjs, 0);
  candStamp_.assign(cuts_.size(), 0);
  best_ = fAll_ ? 0 : lb0_;
  regions_.clear();
  for (int rk = 0; rk < (int)cuts_.size(); ++rk) {
    const KlCut& c = cuts_[rk];
    if (c.q * l_ < best_) break;
    if (fVerbose && (rk % 20000) == 0)
      fprintf(stderr, "[lsv_kl_flex]   search: lead %d/%d q=%d best=%d states=%ld %.1fs\n",
              rk, (int)cuts_.size(), c.q, best_, nStates,
              1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC);
    const int* cn = &coneNodes_[c.coneBeg];
    for (int z = 0; z < c.q; ++z)
      if (cntR_[cn[z]]++ == 0) regionList_.push_back(cn[z]);
    for (int j = 0; j < c.n; ++j)
      if (cntU_[c.leaf[j]]++ == 0) leaves_.push_back(c.leaf[j]);
    isTop_[c.node]++;
    tops_.push_back(rk);
    Dfs(rk);
    tops_.pop_back();
    isTop_[c.node]--;
    for (int j = 0; j < c.n; ++j) cntU_[c.leaf[j]]--;
    leaves_.clear();
    for (int z = 0; z < c.q; ++z) cntR_[cn[z]]--;
    regionList_.clear();
  }
  std::sort(regions_.begin(), regions_.end());
  regions_.erase(std::unique(regions_.begin(), regions_.end()), regions_.end());
  tSearch = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
}

// ----------------------------------------------------------------------------
// Flexibility
//
// A[u] (u in B^n, leaf with the smallest id = MSB) is the set of values c of
// the outputs `outs` (smallest id = MSB) such that no PI assignment x with
// U(x) = u makes some PO differ when the outputs are forced to c.
//
// 1. Random simulation (bit-parallel) finds PI assignments that produce a
//    leaf value u and assignments that expose a forced value c (c not in
//    A[u]).  These are exact witnesses.
//    Leaf values that cannot occur even with free inputs of a small window
//    below U (truth tables over <= 16 window inputs) are never produced.
// 2. SAT decides the rest.  The CNF has one copy C of the logic needed for U
//    and for the affected POs, one copy C' of the transitive fanout of `outs`
//    (the outputs are replaced by free variables p), one XOR per affected PO
//    and their OR mu.  For a leaf value u: if no witness produced u, solve
//    with U = u (UNSAT: every c is allowed).  Then repeatedly solve with
//    U = u, mu = 1 and p restricted (blocking clauses under an activation
//    literal) to the values not refuted yet: a model refutes one more value,
//    UNSAT proves that all remaining values are allowed.
// ----------------------------------------------------------------------------
const int KL_SIM_WORDS = 64;  // 4096 random patterns

class KlFlex {
 public:
  explicit KlFlex(const KlNet& N) : N_(N) {
    varC_.assign(N.nObjs, -1);
    varD_.assign(N.nObjs, -1);
    tfo_.assign(N.nObjs, 0);
    tfi_.assign(N.nObjs, 0);
  }
  void Compute(const std::vector<int>& U, const std::vector<int>& outs,
               std::vector<uint64_t>& A);
  long nSatCalls = 0, nLocalErrors = 0;
  int fVerbose = 0;

 private:
  const KlNet& N_;
  std::vector<int> varC_, varD_;
  std::vector<char> tfo_, tfi_;
  std::vector<uint64_t> sim_, fsim_;  // original / forced values, W words each

  void SimulateOriginal();
  uint64_t LocalProducible(const std::vector<int>& U);
  uint64_t rng_ = 0x9E3779B97F4A7C15ull;
  std::vector<int> topoIdx_;
  uint64_t* Sim(int id) { return &sim_[(size_t)id * KL_SIM_WORDS]; }
  uint64_t* FSim(int id) { return &fsim_[(size_t)id * KL_SIM_WORDS]; }
};

void KlFlex::SimulateOriginal() {
  const int W = KL_SIM_WORDS;
  sim_.assign((size_t)N_.nObjs * W, 0);
  fsim_.assign((size_t)N_.nObjs * W, 0);
  uint64_t& st = rng_;
  auto rnd = [&]() {  // xorshift64*
    st ^= st >> 12;
    st ^= st << 25;
    st ^= st >> 27;
    return st * 0x2545F4914F6CDD1Dull;
  };
  if (N_.constId >= 0)
    for (int w = 0; w < W; ++w) Sim(N_.constId)[w] = ~(uint64_t)0;
  for (int ci : N_.cis)
    for (int w = 0; w < W; ++w) Sim(ci)[w] = rnd();
  for (int x : N_.topo) {
    uint64_t* r = Sim(x);
    const uint64_t* a = Sim(N_.f0[x]);
    const uint64_t* b = Sim(N_.f1[x]);
    uint64_t ma = N_.c0[x] ? ~(uint64_t)0 : 0, mb = N_.c1[x] ? ~(uint64_t)0 : 0;
    for (int w = 0; w < W; ++w) r[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
}

// Leaf values that can occur when the inputs of a small window below U take
// arbitrary values.  The window inputs are a cut of U with at most
// KL_WIN_INPUTS nodes (grown greedily from U by expanding the topologically
// highest node).  Real PI assignments induce a subset of all window input
// values, so a leaf value outside the returned mask is never produced.
const int KL_WIN_INPUTS = 16;

uint64_t KlFlex::LocalProducible(const std::vector<int>& U) {
  const int n = (int)U.size();
  if (topoIdx_.empty()) {
    topoIdx_.assign(N_.nObjs, -1);
    for (int i = 0; i < (int)N_.topo.size(); ++i) topoIdx_[N_.topo[i]] = i;
  }
  // grow the window cut
  std::vector<int> W(U.begin(), U.end());
  std::sort(W.begin(), W.end());
  W.erase(std::unique(W.begin(), W.end()), W.end());
  std::vector<int> stuck;  // AND nodes that cannot be expanded (limit)
  while (true) {
    int best = -1;
    for (int i = 0; i < (int)W.size(); ++i) {
      int x = W[i];
      if (N_.type[x] != 2) continue;
      if (std::find(stuck.begin(), stuck.end(), x) != stuck.end()) continue;
      if (best < 0 || topoIdx_[x] > topoIdx_[W[best]]) best = i;
    }
    if (best < 0) break;
    int x = W[best];
    int add = 0;
    int fs[2] = {N_.f0[x], N_.f1[x]};
    for (int f : fs)
      if (N_.type[f] != 0 && std::find(W.begin(), W.end(), f) == W.end()) ++add;
    if (fs[0] == fs[1]) add = std::min(add, 1);
    if ((int)W.size() - 1 + add > KL_WIN_INPUTS) {
      stuck.push_back(x);
      continue;
    }
    W.erase(W.begin() + best);
    for (int f : fs)
      if (N_.type[f] != 0 && std::find(W.begin(), W.end(), f) == W.end()) W.push_back(f);
  }
  const int nW = (int)W.size();
  const int nWords = nW <= 6 ? 1 : (1 << (nW - 6));
  // truth tables of the window nodes over the window inputs
  std::vector<int> nodes, stack;
  std::map<int, int> slot;
  for (int i = 0; i < nW; ++i) slot[W[i]] = i;
  for (int u : U)
    if (!slot.count(u)) stack.push_back(u);
  while (!stack.empty()) {
    int x = stack.back();
    stack.pop_back();
    if (slot.count(x)) continue;
    slot[x] = -1;  // placeholder, assigned below
    nodes.push_back(x);
    if (N_.type[x] == 2) {
      int fs[2] = {N_.f0[x], N_.f1[x]};
      for (int f : fs)
        if (!slot.count(f)) stack.push_back(f);
    }
  }
  std::sort(nodes.begin(), nodes.end(), [&](int a, int b) { return topoIdx_[a] < topoIdx_[b]; });
  std::vector<uint64_t> tt((size_t)(nW + nodes.size() + 1) * nWords, 0);
  auto T = [&](int s) { return &tt[(size_t)s * nWords]; };
  for (int i = 0; i < nW; ++i) {
    uint64_t* t = T(i);
    for (int w = 0; w < nWords; ++w) {
      if (i < 6) {
        static const uint64_t el[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull,
                                       0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull,
                                       0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
        t[w] = el[i];
      } else {
        t[w] = ((w >> (i - 6)) & 1) ? ~(uint64_t)0 : 0;
      }
    }
  }
  for (size_t j = 0; j < nodes.size(); ++j) slot[nodes[j]] = nW + (int)j;
  for (size_t j = 0; j < nodes.size(); ++j) {
    int x = nodes[j];
    uint64_t* r = T(nW + (int)j);
    if (N_.type[x] != 2) {  // constant node
      for (int w = 0; w < nWords; ++w) r[w] = ~(uint64_t)0;
      continue;
    }
    const uint64_t* a = T(slot[N_.f0[x]]);
    const uint64_t* b = T(slot[N_.f1[x]]);
    uint64_t ma = N_.c0[x] ? ~(uint64_t)0 : 0, mb = N_.c1[x] ? ~(uint64_t)0 : 0;
    for (int w = 0; w < nWords; ++w) r[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
  const int nMin = 1 << nW;
  uint64_t mask = 0;
  std::vector<const uint64_t*> ut(n);
  for (int i = 0; i < n; ++i) ut[i] = T(slot[U[i]]);
  for (int mt = 0; mt < nMin; ++mt) {
    int w = mt >> 6, b = mt & 63;
    uint64_t u = 0;
    for (int i = 0; i < n; ++i) u = (u << 1) | ((ut[i][w] >> b) & 1);
    mask |= (uint64_t)1 << u;
  }
  return mask;
}

void KlFlex::Compute(const std::vector<int>& U, const std::vector<int>& outs,
                     std::vector<uint64_t>& A) {
  const int W = KL_SIM_WORDS;
  const int n = (int)U.size();
  const int m = (int)outs.size();
  const uint64_t nU = (uint64_t)1 << n;
  const uint64_t nC = (uint64_t)1 << m;
  const uint64_t full = (m >= 6) ? ~(uint64_t)0 : (((uint64_t)1 << nC) - 1);
  if (sim_.empty()) SimulateOriginal();
  abctime clkSim = Abc_Clock();

  // transitive fanout of the outputs (they are included), in topological order
  std::vector<int> stack, tfoTopo;
  for (int o : outs)
    if (!tfo_[o]) {
      tfo_[o] = 1;
      stack.push_back(o);
    }
  while (!stack.empty()) {
    int x = stack.back();
    stack.pop_back();
    for (int i = N_.foBeg[x]; i < N_.foBeg[x + 1]; ++i) {
      int y = N_.foList[i];
      if (!tfo_[y]) {
        tfo_[y] = 1;
        stack.push_back(y);
      }
    }
  }
  for (int x : N_.topo)
    if (tfo_[x]) tfoTopo.push_back(x);
  std::vector<int> affected;
  for (int j = 0; j < (int)N_.coDrv.size(); ++j)
    if (tfo_[N_.coDrv[j]]) affected.push_back(j);

  // ---- 1. simulation
  std::vector<char> produced(nU, 0);
  std::vector<uint64_t> refuted(nU, 0);
  std::vector<uint64_t> c0of(nU, 0);
  {
    std::vector<uint8_t> uOf((size_t)W * 64), cOf((size_t)W * 64);
    for (int w = 0; w < W; ++w)
      for (int b = 0; b < 64; ++b) {
        uint64_t u = 0, c = 0;
        for (int i = 0; i < n; ++i) u = (u << 1) | ((Sim(U[i])[w] >> b) & 1);
        for (int j = 0; j < m; ++j) c = (c << 1) | ((Sim(outs[j])[w] >> b) & 1);
        uOf[w * 64 + b] = (uint8_t)u;
        cOf[w * 64 + b] = (uint8_t)c;
        produced[u] = 1;
        c0of[u] = c;
      }
    for (uint64_t c = 0; c < nC; ++c) {
      for (int j = 0; j < m; ++j) {
        uint64_t v = ((c >> (m - 1 - j)) & 1) ? ~(uint64_t)0 : 0;
        uint64_t* r = FSim(outs[j]);
        for (int w = 0; w < W; ++w) r[w] = v;
      }
      for (int x : tfoTopo) {
        bool isOut = false;
        for (int o : outs)
          if (o == x) isOut = true;
        if (isOut) continue;
        int f0 = N_.f0[x], f1 = N_.f1[x];
        const uint64_t* a = tfo_[f0] ? FSim(f0) : Sim(f0);
        const uint64_t* b = tfo_[f1] ? FSim(f1) : Sim(f1);
        uint64_t ma = N_.c0[x] ? ~(uint64_t)0 : 0, mb = N_.c1[x] ? ~(uint64_t)0 : 0;
        uint64_t* r = FSim(x);
        for (int w = 0; w < W; ++w) r[w] = (a[w] ^ ma) & (b[w] ^ mb);
      }
      for (int w = 0; w < W; ++w) {
        uint64_t d = 0;
        for (int j : affected) {
          int dr = N_.coDrv[j];
          d |= Sim(dr)[w] ^ FSim(dr)[w];
        }
        while (d) {
          int b = __builtin_ctzll(d);
          d &= d - 1;
          refuted[uOf[w * 64 + b]] |= (uint64_t)1 << c;
        }
      }
    }
    (void)cOf;
  }

  if (fVerbose > 1) {
    int nProd = 0, nUnd = 0;
    for (uint64_t u = 0; u < nU; ++u) {
      nProd += produced[u];
      if (produced[u] && (full & ~refuted[u] & ~((uint64_t)1 << c0of[u]))) ++nUnd;
    }
    fprintf(stderr, "[lsv_kl_flex]     sim: tfo=%d affectedPOs=%d produced=%d/%llu undecidedProduced=%d %.2fs\n",
            (int)tfoTopo.size(), (int)affected.size(), nProd, (unsigned long long)nU, nUnd,
            1.0 * (Abc_Clock() - clkSim) / CLOCKS_PER_SEC);
  }
  // ---- 2. SAT for what simulation did not decide
  uint64_t localMask = ~(uint64_t)0;
  for (uint64_t u = 0; u < nU; ++u)
    if (!produced[u]) {
      localMask = LocalProducible(U);
      break;
    }
  for (uint64_t u = 0; u < nU; ++u)
    if (produced[u] && !((localMask >> u) & 1)) {
      ++nLocalErrors;  // cannot happen; keep exactness if it ever does
      localMask = ~(uint64_t)0;
    }
  if (fVerbose > 1) {
    int nLoc = 0;
    for (uint64_t u = 0; u < nU; ++u) nLoc += (int)((localMask >> u) & 1);
    fprintf(stderr, "[lsv_kl_flex]     window: %d/%llu leaf values possible locally\n", nLoc,
            (unsigned long long)nU);
  }
  bool needSat = false;
  for (uint64_t u = 0; u < nU && !needSat; ++u) {
    // undecided: u never seen, or some value is neither refuted nor c0
    if (!produced[u]) {
      if ((localMask >> u) & 1) needSat = true;
    } else if ((full & ~refuted[u] & ~((uint64_t)1 << c0of[u])) != 0) needSat = true;
  }
  A.assign(nU, 0);
  if (!needSat) {
    for (uint64_t u = 0; u < nU; ++u) A[u] = full & ~refuted[u];
  } else {
    // transitive fanin of the leaves and of the affected PO drivers
    std::vector<int> tfiList;
    for (int u : U)
      if (!tfi_[u]) {
        tfi_[u] = 1;
        stack.push_back(u);
      }
    for (int j : affected) {
      int d = N_.coDrv[j];
      if (!tfi_[d]) {
        tfi_[d] = 1;
        stack.push_back(d);
      }
    }
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      tfiList.push_back(x);
      if (N_.type[x] != 2) continue;
      int fs[2] = {N_.f0[x], N_.f1[x]};
      for (int f : fs)
        if (!tfi_[f]) {
          tfi_[f] = 1;
          stack.push_back(f);
        }
    }
    int nVars = 0;
    for (int x : tfiList) varC_[x] = nVars++;
    std::vector<int> varP(m);
    for (int j = 0; j < m; ++j) varP[j] = nVars++;
    for (int j = 0; j < m; ++j) varD_[outs[j]] = varP[j];
    for (int x : tfiList)
      if (tfo_[x] && varD_[x] < 0 && N_.type[x] == 2) varD_[x] = nVars++;
    std::vector<int> varX(affected.size());
    for (size_t j = 0; j < affected.size(); ++j) varX[j] = nVars++;
    const int varMu = nVars++;
    const int varAct0 = nVars;
    nVars += (int)nU;  // one activation literal per leaf value

    KlSat* pSat = KlSatNew(nVars);
    bool okCnf = true;
    int lits[8];
    auto add = [&](int nl) {
      if (!KlSatAdd(pSat, lits, lits + nl)) okCnf = false;
    };
    auto andClauses = [&](int y, int a, int ca, int b, int cb) {
      int la = Abc_Var2Lit(a, ca), lb = Abc_Var2Lit(b, cb);
      lits[0] = Abc_Var2Lit(y, 1);
      lits[1] = la;
      add(2);
      lits[0] = Abc_Var2Lit(y, 1);
      lits[1] = lb;
      add(2);
      lits[0] = Abc_Var2Lit(y, 0);
      lits[1] = Abc_LitNot(la);
      lits[2] = Abc_LitNot(lb);
      add(3);
    };
    for (int x : tfiList) {
      if (N_.type[x] == 0) {  // constant-1 node
        lits[0] = Abc_Var2Lit(varC_[x], 0);
        add(1);
      } else if (N_.type[x] == 2) {
        andClauses(varC_[x], varC_[N_.f0[x]], N_.c0[x], varC_[N_.f1[x]], N_.c1[x]);
      }
    }
    auto varCp = [&](int f) { return varD_[f] >= 0 ? varD_[f] : varC_[f]; };
    for (int x : tfiList) {
      if (!tfo_[x] || N_.type[x] != 2) continue;
      bool isOut = false;
      for (int o : outs)
        if (o == x) isOut = true;
      if (isOut) continue;
      andClauses(varD_[x], varCp(N_.f0[x]), N_.c0[x], varCp(N_.f1[x]), N_.c1[x]);
    }
    for (size_t j = 0; j < affected.size(); ++j) {
      int d = N_.coDrv[affected[j]];
      int a = varC_[d], b = varCp(d), x = varX[j];
      lits[0] = Abc_Var2Lit(x, 1); lits[1] = Abc_Var2Lit(a, 0); lits[2] = Abc_Var2Lit(b, 0); add(3);
      lits[0] = Abc_Var2Lit(x, 1); lits[1] = Abc_Var2Lit(a, 1); lits[2] = Abc_Var2Lit(b, 1); add(3);
      lits[0] = Abc_Var2Lit(x, 0); lits[1] = Abc_Var2Lit(a, 1); lits[2] = Abc_Var2Lit(b, 0); add(3);
      lits[0] = Abc_Var2Lit(x, 0); lits[1] = Abc_Var2Lit(a, 0); lits[2] = Abc_Var2Lit(b, 1); add(3);
    }
    {
      std::vector<int> big;
      big.push_back(Abc_Var2Lit(varMu, 1));
      for (int x : varX) big.push_back(Abc_Var2Lit(x, 0));
      if (!KlSatAdd(pSat, big.data(), big.data() + big.size()))
        okCnf = false;
      for (int x : varX) {
        lits[0] = Abc_Var2Lit(varMu, 0);
        lits[1] = Abc_Var2Lit(x, 1);
        add(2);
      }
    }

    std::vector<int> assump(n + 2);
    for (uint64_t u = 0; u < nU; ++u) {
      for (int i = 0; i < n; ++i) {
        int bit = (int)((u >> (n - 1 - i)) & 1);
        assump[i] = Abc_Var2Lit(varC_[U[i]], !bit);
      }
      if (!produced[u] && !((localMask >> u) & 1)) {  // impossible in a window
        A[u] = full;
        continue;
      }
      if (!produced[u]) {
        ++nSatCalls;
        abctime clkS = Abc_Clock();
        int st = okCnf ? KlSatSolve(pSat, assump.data(), assump.data() + n)
                       : -1;
        if (fVerbose > 1)
          fprintf(stderr, "[lsv_kl_flex]     u=%llu produced? %s %.2fs\n", (unsigned long long)u,
                  st == 1 ? "SAT" : "UNSAT", 1.0 * (Abc_Clock() - clkS) / CLOCKS_PER_SEC);
        assert(st == 1 || st == -1);  // no limits are set
        if (st != 1) {  // u is never produced: every value is allowed
          A[u] = full;
          continue;
        }
        produced[u] = 1;
        uint64_t c0 = 0;
        for (int j = 0; j < m; ++j)
          if (KlSatValue(pSat, varC_[outs[j]])) c0 |= (uint64_t)1 << (m - 1 - j);
        c0of[u] = c0;
      }
      // values still undecided (c0 is always allowed)
      uint64_t undecided = full & ~refuted[u] & ~((uint64_t)1 << c0of[u]);
      const int act = varAct0 + (int)u;
      // block every value that is not undecided
      for (uint64_t c = 0; c < nC && undecided; ++c) {
        if ((undecided >> c) & 1) continue;
        lits[0] = Abc_Var2Lit(act, 1);
        for (int j = 0; j < m; ++j)
          lits[1 + j] = Abc_Var2Lit(varP[j], (int)((c >> (m - 1 - j)) & 1));
        add(1 + m);
      }
      while (undecided && okCnf) {
        assump[n] = Abc_Var2Lit(varMu, 0);
        assump[n + 1] = Abc_Var2Lit(act, 0);
        ++nSatCalls;
        abctime clkS = Abc_Clock();
        int st = KlSatSolve(pSat, assump.data(), assump.data() + n + 2);
        if (fVerbose > 1)
          fprintf(stderr, "[lsv_kl_flex]     u=%llu undecided=%llx %s %.2fs\n", (unsigned long long)u,
                  (unsigned long long)undecided, st == 1 ? "SAT" : "UNSAT",
                  1.0 * (Abc_Clock() - clkS) / CLOCKS_PER_SEC);
        assert(st == 1 || st == -1);
        if (st != 1) break;  // no remaining value is observable
        uint64_t c = 0;
        for (int j = 0; j < m; ++j)
          if (KlSatValue(pSat, varP[j])) c |= (uint64_t)1 << (m - 1 - j);
        // the model exposes c under u (blocking makes c undecided before)
        refuted[u] |= (uint64_t)1 << c;
        undecided &= ~((uint64_t)1 << c);
        lits[0] = Abc_Var2Lit(act, 1);
        for (int j = 0; j < m; ++j)
          lits[1 + j] = Abc_Var2Lit(varP[j], (int)((c >> (m - 1 - j)) & 1));
        add(1 + m);
      }
      A[u] = full & ~refuted[u];
      // retire the activation literal
      lits[0] = Abc_Var2Lit(act, 1);
      add(1);
    }
    KlSatDelete(pSat);
    for (int x : tfiList) {
      tfi_[x] = 0;
      varC_[x] = -1;
      varD_[x] = -1;
    }
    for (int o : outs) varD_[o] = -1;
  }
  for (int x : tfoTopo) tfo_[x] = 0;
}

// ----------------------------------------------------------------------------
// Command
// ----------------------------------------------------------------------------
int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, fVerbose = 0, fAll = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "avh")) != EOF) {
    switch (c) {
      case 'a':
        fAll ^= 1;
        break;
      case 'v':
        ++fVerbose;
        break;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not strashed (run \"strash\" first).\n");
    return 1;
  }
  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 1 || k > KL_KMAX || l < 1 || l > KL_LMAX) {
      Abc_Print(-1, "Require 1 <= k <= %d and 1 <= l <= %d.\n", KL_KMAX, KL_LMAX);
      return 1;
    }
    abctime clk = Abc_Clock();
    KlNet N;
    KlBuildNet(pNtk, N);
    KlEnum E(N, k, l, fAll != 0);
    E.fVerbose = fVerbose;
    E.Run();
    abctime clkEnum = Abc_Clock() - clk;

    KlFlex F(N);
    F.fVerbose = fVerbose;
    std::vector<std::string> lines;
    std::vector<uint64_t> A;
    // Flex(U, Out) depends only on the leaves and the outputs
    std::map<std::pair<std::vector<int>, std::vector<int>>, std::vector<uint64_t>> flexCache;
    char buf[64];
    for (const KlRegion& R : E.regions()) {
      auto key = std::make_pair(R.leaves, R.outs);
      auto hit = flexCache.find(key);
      if (hit != flexCache.end()) {
        A = hit->second;
      } else {
        abctime clkR = Abc_Clock();
        long calls0 = F.nSatCalls;
        F.Compute(R.leaves, R.outs, A);
        flexCache[key] = A;
        if (fVerbose)
          fprintf(stderr, "[lsv_kl_flex]   flex region %d/%d: |U|=%d |Out|=%d sat=%ld %.2fs\n",
                  (int)flexCache.size(), (int)E.regions().size(), (int)R.leaves.size(),
                  (int)R.outs.size(), F.nSatCalls - calls0,
                  1.0 * (Abc_Clock() - clkR) / CLOCKS_PER_SEC);
      }
      const int n = (int)R.leaves.size();
      const int mo = (int)R.outs.size();
      // V = outs u W, W a subset of R \ outs with |V| <= l
      std::vector<int> extra;
      for (int x : R.nodes)
        if (!std::binary_search(R.outs.begin(), R.outs.end(), x)) extra.push_back(x);
      std::string leafStr;
      for (int i = 0; i < n; ++i) {
        snprintf(buf, sizeof(buf), "%s%d", i ? " " : "", R.leaves[i]);
        leafStr += buf;
      }
      std::vector<int> pick;
      // enumerate subsets of extra with size <= l - mo (combinations)
      std::vector<std::vector<int>> subsets;
      subsets.push_back(std::vector<int>());
      for (int sz = 1; sz <= l - mo && sz <= (int)extra.size(); ++sz) {
        std::vector<int> idx(sz);
        for (int i = 0; i < sz; ++i) idx[i] = i;
        while (true) {
          std::vector<int> s;
          for (int i : idx) s.push_back(extra[i]);
          subsets.push_back(s);
          int i = sz - 1;
          while (i >= 0 && idx[i] == (int)extra.size() - sz + i) --i;
          if (i < 0) break;
          ++idx[i];
          for (int j = i + 1; j < sz; ++j) idx[j] = idx[j - 1] + 1;
        }
      }
      for (const std::vector<int>& W : subsets) {
        std::vector<int> V = R.outs;
        V.insert(V.end(), W.begin(), W.end());
        std::sort(V.begin(), V.end());
        const int mv = (int)V.size();
        // position of every output inside V
        std::vector<int> posInV(mo);
        for (int j = 0; j < mo; ++j)
          posInV[j] = (int)(std::lower_bound(V.begin(), V.end(), R.outs[j]) - V.begin());
        std::string line;
        for (int i = 0; i < mv; ++i) {
          snprintf(buf, sizeof(buf), "%s%d", i ? " " : "", V[i]);
          line += buf;
        }
        line += ": ";
        line += leafStr;
        line += ":";
        for (uint64_t u = 0; u < ((uint64_t)1 << n); ++u) {
          uint64_t mask = 0;
          for (uint64_t cv = 0; cv < ((uint64_t)1 << mv); ++cv) {
            uint64_t co = 0;
            for (int j = 0; j < mo; ++j)
              if ((cv >> (mv - 1 - posInV[j])) & 1) co |= (uint64_t)1 << (mo - 1 - j);
            if ((A[u] >> co) & 1) mask |= (uint64_t)1 << cv;
          }
          snprintf(buf, sizeof(buf), " %llX", (unsigned long long)mask);
          line += buf;
        }
        lines.push_back(line);
      }
    }
    std::sort(lines.begin(), lines.end());
    for (const std::string& s : lines) printf("%s\n", s.c_str());
    if (fVerbose) {
      fprintf(stderr,
              "[lsv_kl_flex] ands=%d fullCuts=%ld usefulCuts=%ld rcuts=%ld "
              "states=%ld best=%d regions=%d lines=%d satCalls=%ld localErr=%ld cuts=%.2fs rcuts=%.2fs "
              "useful=%.2fs search=%.2fs enum=%.2fs total=%.2fs\n",
              (int)N.topo.size(), E.nFullCuts, E.nUsefulCuts, E.nRcuts, E.nStates,
              E.best(), (int)E.regions().size(), (int)lines.size(), F.nSatCalls,
              F.nLocalErrors, E.tCuts,
              E.tRcuts, E.tUseful, E.tSearch, 1.0 * clkEnum / CLOCKS_PER_SEC,
              1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC);
    }
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-avh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum-size KL cuts (|U| <= k, |V| <= l)\n");
  Abc_Print(-2, "\t        and the flexibility of each of them\n");
  Abc_Print(-2, "\t-a    : print every KL cut instead of the maximum ones\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

}  // namespace

// Registered from lsvCmd.cpp.
int Lsv_CommandKlFlexEntry(Abc_Frame_t* pAbc, int argc, char** argv) {
  return Lsv_CommandKlFlex(pAbc, argc, argv);
}
