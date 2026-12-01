#include <stdint.h>
#include <stdlib.h>
#include <algorithm>
#include <iterator>
#include <set>
#include <vector>
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

namespace {

typedef std::vector<int> IntVec;

// A candidate (root, cut) pair: the cut is a k-feasible cut of the root in
// which every leaf is reached from the root without passing another leaf.
struct RootCut {
  int root;
  IntVec leaves;    // sorted
  IntVec interior;  // nodes visited from root, excluding root and leaves
};

struct KLCut {
  IntVec roots;   // sorted
  IntVec leaves;  // sorted
  int size;
};

static bool PairRootGreater(const RootCut& a, const RootCut& b) {
  return a.root > b.root;
}

class KLEnumerator {
 public:
  KLEnumerator(Abc_Ntk_t* pNtk, int k, int l, int fAll)
      : pNtk_(pNtk), k_(k), l_(l), fAll_(fAll), nObjs_(Abc_NtkObjNumMax(pNtk)),
        leafCnt_(nObjs_, 0), forbidCnt_(nObjs_, 0), isRoot_(nObjs_, 0),
        visit_(nObjs_, 0), visitId_(0), maxSize_(0), curNodes_(0) {}

  void Run(std::vector<KLCut>& result);

 private:
  Abc_Ntk_t* pNtk_;
  int k_, l_, fAll_, nObjs_;
  std::vector<RootCut> pairs_;  // sorted by decreasing root id
  std::vector<size_t> groupEnd_;  // first pair after the pairs of the same root
  std::vector<std::vector<int> > leafPairs_;  // pairs containing a leaf
  std::vector<std::vector<int> > sizePairs_;  // pairs with a given # leaves
  std::vector<int> leafCnt_;    // # chosen cuts containing node as a leaf
  std::vector<int> forbidCnt_;  // # chosen pairs with node as root/interior
  std::vector<char> isRoot_;     // node is a chosen root
  std::vector<unsigned> visit_;
  unsigned visitId_;
  std::vector<int> chosen_;  // indices into pairs_
  IntVec curLeaves_;
  int maxSize_;
  int curNodes_;            // # nodes with forbidCnt_ > 0 (= size of the cut)
  std::vector<int> topSum_;  // topSum_[4*p+r-1]: sum of the r largest pair sizes in pairs_[p..]
  std::vector<KLCut> best_;

  Abc_Obj_t* Obj(int id) const { return Abc_NtkObj(pNtk_, id); }
  void NewVisit() {
    if (++visitId_ == 0) {
      std::fill(visit_.begin(), visit_.end(), 0u);
      visitId_ = 1;
    }
  }
  void EnumerateCuts(std::vector<std::vector<IntVec> >& cuts);
  bool BuildPair(int root, const IntVec& cut, RootCut& rc);
  bool LeafHasFreePath(int leaf);
  bool LeavesMinimal();
  void Search(size_t start);
  void Evaluate();
  void CollectInterior(IntVec& inter);
  bool Escapes(int x) const;
  bool K4Dead(int lastRoot);
};

// k-feasible cut enumeration (as in PA1) in topological order.
void KLEnumerator::EnumerateCuts(std::vector<std::vector<IntVec> >& cuts) {
  cuts.assign(nObjs_, std::vector<IntVec>());
  cuts[Abc_ObjId(Abc_AigConst1(pNtk_))].push_back(IntVec());
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk_, pObj, i) {
    cuts[Abc_ObjId(pObj)].push_back(IntVec(1, Abc_ObjId(pObj)));
  }
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk_, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    if (!Abc_ObjIsNode(pObj)) continue;
    int id = Abc_ObjId(pObj);
    std::vector<IntVec>& nodeCuts = cuts[id];
    std::set<IntVec> seen;
    nodeCuts.push_back(IntVec(1, id));
    seen.insert(nodeCuts.back());
    const std::vector<IntVec>& c0 = cuts[Abc_ObjFaninId0(pObj)];
    const std::vector<IntVec>& c1 = cuts[Abc_ObjFaninId1(pObj)];
    for (size_t a = 0; a < c0.size(); ++a) {
      for (size_t b = 0; b < c1.size(); ++b) {
        IntVec merged;
        std::set_union(c0[a].begin(), c0[a].end(), c1[b].begin(), c1[b].end(),
                       std::back_inserter(merged));
        if ((int)merged.size() <= k_ && seen.insert(merged).second)
          nodeCuts.push_back(merged);
      }
    }
  }
  Vec_PtrFree(vNodes);
}

// Traverse from root towards the PIs, stopping at the leaves. Fails if some
// leaf is not reached (then this cut is never the cut a KL cut induces on the
// root) or if a leaf has no path to a PI avoiding the other leaves (then every
// leaf set containing this cut violates (K3)).
bool KLEnumerator::BuildPair(int root, const IntVec& cut, RootCut& rc) {
  rc.root = root;
  rc.leaves = cut;
  rc.interior.clear();
  for (size_t i = 0; i < cut.size(); ++i) leafCnt_[cut[i]]++;
  NewVisit();
  int nReached = 0;
  std::vector<int> stack(1, root);
  visit_[root] = visitId_;
  bool ok = true;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (leafCnt_[id]) {
      nReached++;
      continue;
    }
    Abc_Obj_t* pObj = Obj(id);
    if (!Abc_ObjIsNode(pObj)) {
      if (Abc_ObjIsCi(pObj)) ok = false;  // not a cut (cannot happen)
      continue;
    }
    if (id != root) rc.interior.push_back(id);
    int f[2] = {Abc_ObjFaninId0(pObj), Abc_ObjFaninId1(pObj)};
    for (int j = 0; j < 2; ++j) {
      if (visit_[f[j]] != visitId_) {
        visit_[f[j]] = visitId_;
        stack.push_back(f[j]);
      }
    }
  }
  if (ok && nReached != (int)cut.size()) ok = false;
  if (ok) {
    for (size_t i = 0; i < cut.size() && ok; ++i)
      if (!LeafHasFreePath(cut[i])) ok = false;
  }
  for (size_t i = 0; i < cut.size(); ++i) leafCnt_[cut[i]]--;
  std::sort(rc.interior.begin(), rc.interior.end());
  return ok;
}

// Is there a path from leaf to a PI that avoids all other current leaves
// (nodes with leafCnt_ > 0)?
bool KLEnumerator::LeafHasFreePath(int leaf) {
  NewVisit();
  std::vector<int> stack(1, leaf);
  visit_[leaf] = visitId_;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    Abc_Obj_t* pObj = Obj(id);
    if (Abc_ObjIsCi(pObj)) return true;
    if (!Abc_ObjIsNode(pObj)) continue;  // constant
    int f[2] = {Abc_ObjFaninId0(pObj), Abc_ObjFaninId1(pObj)};
    for (int j = 0; j < 2; ++j) {
      if (visit_[f[j]] != visitId_ && !leafCnt_[f[j]]) {
        visit_[f[j]] = visitId_;
        stack.push_back(f[j]);
      }
    }
  }
  return false;
}

bool KLEnumerator::LeavesMinimal() {
  for (size_t i = 0; i < curLeaves_.size(); ++i)
    if (!LeafHasFreePath(curLeaves_[i])) return false;
  return true;
}

// Collect the interior (cut nodes that are not roots) of the current selection.
void KLEnumerator::CollectInterior(IntVec& inter) {
  inter.clear();
  NewVisit();
  for (size_t i = 0; i < chosen_.size(); ++i) {
    const IntVec& in = pairs_[chosen_[i]].interior;
    for (size_t j = 0; j < in.size(); ++j) {
      int x = in[j];
      if (!isRoot_[x] && visit_[x] != visitId_) {
        visit_[x] = visitId_;
        inter.push_back(x);
      }
    }
  }
}

// Does interior node x have a fanout outside the cut (or drive a PO)?
bool KLEnumerator::Escapes(int x) const {
  Abc_Obj_t* pFanout;
  int j;
  Abc_ObjForEachFanout(Obj(x), pFanout, j) {
    if (!forbidCnt_[Abc_ObjId(pFanout)]) return true;  // includes COs
  }
  return false;
}

// Check (K4) for the current selection and record it if it is a KL cut.
void KLEnumerator::Evaluate() {
  // The size of the cut is the number of roots and interior nodes.
  if (curNodes_ < maxSize_ && !fAll_) return;
  IntVec inter;
  CollectInterior(inter);
  for (size_t i = 0; i < inter.size(); ++i)
    if (Escapes(inter[i])) return;

  int size = curNodes_;
  if (size > maxSize_ && !fAll_) {
    maxSize_ = size;
    best_.clear();
  }
  KLCut cut;
  for (size_t i = 0; i < chosen_.size(); ++i)
    cut.roots.push_back(pairs_[chosen_[i]].root);
  std::sort(cut.roots.begin(), cut.roots.end());
  cut.leaves = curLeaves_;
  cut.size = size;
  best_.push_back(cut);
}

// Roots are added in decreasing id order, so a non-root cut node x above the
// last root can never become a root, and none of its fanouts (all above x)
// can join the cut later. If such a node escapes, (K4) can never hold.
bool KLEnumerator::K4Dead(int lastRoot) {
  IntVec inter;
  CollectInterior(inter);
  for (size_t i = 0; i < inter.size(); ++i)
    if (inter[i] > lastRoot && Escapes(inter[i])) return true;
  return false;
}

// Depth-first search over sets of (root, cut) pairs; pairs_ is sorted by
// decreasing root and each root is used at most once.
// Invariant: no leaf of a chosen cut is a root or interior node of another
// chosen pair. Under this invariant, the cut chosen for each root is exactly
// the set of leaves that root reaches, so each (U, V) is generated once.
void KLEnumerator::Search(size_t start) {
  if (!chosen_.empty()) Evaluate();
  if ((int)chosen_.size() >= l_) return;
  int nFree = l_ - (int)chosen_.size();
  if (!fAll_ && curNodes_ + topSum_[4 * start + nFree - 1] < maxSize_) return;

  // Candidates: a cut with more leaves than the remaining budget must share
  // a leaf with the current leaf set.
  int budget = k_ - (int)curLeaves_.size();
  std::vector<int> cands;
  for (int sz = 1; sz <= budget && sz <= k_; ++sz) {
    const std::vector<int>& lst = sizePairs_[sz];
    cands.insert(cands.end(),
                 std::lower_bound(lst.begin(), lst.end(), (int)start),
                 lst.end());
  }
  for (size_t i = 0; i < curLeaves_.size(); ++i) {
    const std::vector<int>& lst = leafPairs_[curLeaves_[i]];
    for (std::vector<int>::const_iterator it =
             std::lower_bound(lst.begin(), lst.end(), (int)start);
         it != lst.end(); ++it)
      if ((int)pairs_[*it].leaves.size() > budget) cands.push_back(*it);
  }
  std::sort(cands.begin(), cands.end());
  cands.erase(std::unique(cands.begin(), cands.end()), cands.end());

  // Keep the candidates compatible with the current selection. Every pair
  // added deeper in this branch is one of them, so the sum of the nFree
  // largest remaining ones bounds the size reachable from here.
  std::vector<int> valid;
  for (size_t ci = 0; ci < cands.size(); ++ci) {
    const RootCut& rc = pairs_[cands[ci]];
    int nUnion = (int)curLeaves_.size();
    bool ok = !leafCnt_[rc.root];
    for (size_t i = 0; i < rc.leaves.size() && ok; ++i) {
      int w = rc.leaves[i];
      if (forbidCnt_[w] || (!leafCnt_[w] && ++nUnion > k_)) ok = false;
    }
    for (size_t i = 0; i < rc.interior.size() && ok; ++i)
      if (leafCnt_[rc.interior[i]]) ok = false;
    if (ok) valid.push_back(cands[ci]);
  }
  std::vector<int> bound(valid.size() + 1, 0);
  if (!fAll_) {
    int top[4] = {0, 0, 0, 0};
    for (size_t ci = valid.size(); ci-- > 0;) {
      int sz = 1 + (int)pairs_[valid[ci]].interior.size();
      for (int r = 0; r < nFree; ++r)
        if (sz > top[r]) std::swap(sz, top[r]);
      int sum = 0;
      for (int r = 0; r < nFree; ++r) sum += top[r];
      bound[ci] = sum;
    }
  }

  for (size_t ci = 0; ci < valid.size(); ++ci) {
    if (!fAll_ && curNodes_ + bound[ci] < maxSize_) break;
    size_t p = valid[ci];
    const RootCut& rc = pairs_[p];

    // apply
    IntVec saved = curLeaves_;
    for (size_t i = 0; i < rc.leaves.size(); ++i) leafCnt_[rc.leaves[i]]++;
    if (forbidCnt_[rc.root]++ == 0) curNodes_++;
    for (size_t i = 0; i < rc.interior.size(); ++i)
      if (forbidCnt_[rc.interior[i]]++ == 0) curNodes_++;
    isRoot_[rc.root] = 1;
    IntVec merged;
    std::set_union(curLeaves_.begin(), curLeaves_.end(), rc.leaves.begin(),
                   rc.leaves.end(), std::back_inserter(merged));
    curLeaves_.swap(merged);
    chosen_.push_back((int)p);

    // (K3) only gets harder when leaves are added, so prune on it.
    if (!K4Dead(rc.root) && LeavesMinimal())
      Search(groupEnd_[p]);  // skip the other cuts of this root

    // undo
    chosen_.pop_back();
    curLeaves_.swap(saved);
    isRoot_[rc.root] = 0;
    for (size_t i = 0; i < rc.leaves.size(); ++i) leafCnt_[rc.leaves[i]]--;
    if (--forbidCnt_[rc.root] == 0) curNodes_--;
    for (size_t i = 0; i < rc.interior.size(); ++i)
      if (--forbidCnt_[rc.interior[i]] == 0) curNodes_--;
  }
}

void KLEnumerator::Run(std::vector<KLCut>& result) {
  std::vector<std::vector<IntVec> > cuts;
  EnumerateCuts(cuts);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk_, pObj, i) {
    int id = Abc_ObjId(pObj);
    const std::vector<IntVec>& nodeCuts = cuts[id];
    for (size_t j = 0; j < nodeCuts.size(); ++j) {
      const IntVec& c = nodeCuts[j];
      if (c.empty() || std::binary_search(c.begin(), c.end(), id)) continue;
      RootCut rc;
      if (BuildPair(id, c, rc)) pairs_.push_back(rc);
    }
  }
  // Visit roots in decreasing id order: nodes near the outputs have larger
  // cones, so large cuts are found early and the bound prunes more.
  std::stable_sort(pairs_.begin(), pairs_.end(), PairRootGreater);
  size_t nPairs = pairs_.size();
  topSum_.assign(4 * (nPairs + 1), 0);
  int top[4] = {0, 0, 0, 0};
  for (size_t p = nPairs; p-- > 0;) {
    int sz = 1 + (int)pairs_[p].interior.size();
    for (int r = 0; r < 4; ++r) {
      if (sz > top[r]) std::swap(sz, top[r]);
    }
    for (int r = 0, sum = 0; r < 4; ++r) {
      sum += top[r];
      topSum_[4 * p + r] = sum;
    }
  }
  groupEnd_.assign(nPairs, nPairs);
  for (size_t p = nPairs; p-- > 0;)
    if (p + 1 < nPairs && pairs_[p + 1].root == pairs_[p].root)
      groupEnd_[p] = groupEnd_[p + 1];
    else
      groupEnd_[p] = p + 1;
  leafPairs_.assign(nObjs_, std::vector<int>());
  sizePairs_.assign(k_ + 1, std::vector<int>());
  for (size_t p = 0; p < nPairs; ++p) {
    const IntVec& lv = pairs_[p].leaves;
    sizePairs_[lv.size()].push_back((int)p);
    for (size_t i = 0; i < lv.size(); ++i) leafPairs_[lv[i]].push_back((int)p);
  }
  Search(0);
  result.swap(best_);
}

// ---------------------------------------------------------------
// Flexibility computation: random simulation + SAT
// ---------------------------------------------------------------
static const int kSimWords = 32;  // 2048 random patterns

class FlexSolver {
 public:
  FlexSolver(Abc_Ntk_t* pNtk, Vec_Ptr_t* vTopo);
  void Compute(const KLCut& cut, std::vector<unsigned>& masks);

 private:
  Abc_Ntk_t* pNtk_;
  Vec_Ptr_t* vTopo_;              // all nodes in topological order
  std::vector<uint64_t> sim_;     // original values, kSimWords per object
  std::vector<uint64_t> simF_;    // values with the roots forced
  uint64_t* Sim(int id) { return &sim_[(size_t)id * kSimWords]; }
  uint64_t* SimF(int id) { return &simF_[(size_t)id * kSimWords]; }
};

FlexSolver::FlexSolver(Abc_Ntk_t* pNtk, Vec_Ptr_t* vTopo)
    : pNtk_(pNtk), vTopo_(vTopo) {
  size_t nObjs = Abc_NtkObjNumMax(pNtk);
  sim_.assign(nObjs * kSimWords, 0);
  simF_.assign(nObjs * kSimWords, 0);
  uint64_t seed = 0x9E3779B97F4A7C15ull;
  Abc_Obj_t* pObj;
  int i;
  uint64_t* pC = Sim(Abc_ObjId(Abc_AigConst1(pNtk)));
  for (int w = 0; w < kSimWords; ++w) pC[w] = ~(uint64_t)0;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    uint64_t* p = Sim(Abc_ObjId(pObj));
    for (int w = 0; w < kSimWords; ++w) {  // xorshift64*
      seed ^= seed >> 12; seed ^= seed << 25; seed ^= seed >> 27;
      p[w] = seed * 0x2545F4914F6CDD1Dull;
    }
  }
  Vec_PtrForEachEntry(Abc_Obj_t*, vTopo, pObj, i) {
    if (!Abc_ObjIsNode(pObj)) continue;
    uint64_t* p = Sim(Abc_ObjId(pObj));
    uint64_t* p0 = Sim(Abc_ObjFaninId0(pObj));
    uint64_t* p1 = Sim(Abc_ObjFaninId1(pObj));
    uint64_t m0 = Abc_ObjFaninC0(pObj) ? ~(uint64_t)0 : 0;
    uint64_t m1 = Abc_ObjFaninC1(pObj) ? ~(uint64_t)0 : 0;
    for (int w = 0; w < kSimWords; ++w) p[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
  }
}

static void AddAnd(sat_solver* s, int z, int a, int b) {
  // z = a & b, a and b are literals
  lit c[3];
  c[0] = Abc_Var2Lit(z, 1); c[1] = a;
  sat_solver_addclause(s, c, c + 2);
  c[0] = Abc_Var2Lit(z, 1); c[1] = b;
  sat_solver_addclause(s, c, c + 2);
  c[0] = Abc_Var2Lit(z, 0); c[1] = Abc_LitNot(a); c[2] = Abc_LitNot(b);
  sat_solver_addclause(s, c, c + 3);
}

static void AddXor(sat_solver* s, int z, int a, int b) {
  // z = a ^ b, a and b are literals
  lit c[3];
  c[0] = Abc_Var2Lit(z, 1); c[1] = a; c[2] = b;
  sat_solver_addclause(s, c, c + 3);
  c[0] = Abc_Var2Lit(z, 1); c[1] = Abc_LitNot(a); c[2] = Abc_LitNot(b);
  sat_solver_addclause(s, c, c + 3);
  c[0] = Abc_Var2Lit(z, 0); c[1] = Abc_LitNot(a); c[2] = b;
  sat_solver_addclause(s, c, c + 3);
  c[0] = Abc_Var2Lit(z, 0); c[1] = a; c[2] = Abc_LitNot(b);
  sat_solver_addclause(s, c, c + 3);
}

void FlexSolver::Compute(const KLCut& cut, std::vector<unsigned>& masks) {
  int nObjs = Abc_NtkObjNumMax(pNtk_);
  int n = (int)cut.leaves.size();
  int m = (int)cut.roots.size();
  unsigned nU = 1u << n, nC = 1u << m;
  unsigned full = (1u << nC) - 1;
  masks.assign(nU, full);

  // Roots and their transitive fanout.
  std::vector<int> rootIdx(nObjs, -1);
  for (int j = 0; j < m; ++j) rootIdx[cut.roots[j]] = j;
  std::vector<char> inTfo(nObjs, 0);  // node is a root or in TFO of a root
  std::vector<Abc_Obj_t*> tfo;        // non-root TFO nodes, topological
  Abc_Obj_t* pObj;
  int i;
  Vec_PtrForEachEntry(Abc_Obj_t*, vTopo_, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (rootIdx[id] >= 0) {
      inTfo[id] = 1;
    } else if (Abc_ObjIsNode(pObj) &&
               (inTfo[Abc_ObjFaninId0(pObj)] || inTfo[Abc_ObjFaninId1(pObj)])) {
      inTfo[id] = 1;
      tfo.push_back(pObj);
    }
  }
  std::vector<int> affected;  // drivers of POs in the TFO of the roots
  Abc_NtkForEachCo(pNtk_, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    if (inTfo[d]) affected.push_back(d);
  }
  if (affected.empty()) return;  // forcing the roots is never observable

  // ---- Random simulation ----
  // known[u]: u is produced; rootVal[u]: original root values for u;
  // bad[u]: root values known to be observable for u.
  std::vector<char> known(nU, 0);
  std::vector<unsigned> rootVal(nU, 0), bad(nU, 0);
  const int nPat = kSimWords * 64;
  std::vector<unsigned> uOf(nPat, 0);
  for (int t = 0; t < nPat; ++t) {
    int w = t >> 6, b = t & 63;
    unsigned u = 0, c0 = 0;
    for (int j = 0; j < n; ++j) u = (u << 1) | ((Sim(cut.leaves[j])[w] >> b) & 1);
    for (int j = 0; j < m; ++j) c0 = (c0 << 1) | ((Sim(cut.roots[j])[w] >> b) & 1);
    uOf[t] = u;
    known[u] = 1;
    rootVal[u] = c0;
  }
  for (unsigned c = 0; c < nC; ++c) {
    for (int j = 0; j < m; ++j) {
      uint64_t v = ((c >> (m - 1 - j)) & 1) ? ~(uint64_t)0 : 0;
      uint64_t* p = SimF(cut.roots[j]);
      for (int w = 0; w < kSimWords; ++w) p[w] = v;
    }
    for (size_t t = 0; t < tfo.size(); ++t) {
      Abc_Obj_t* pN = tfo[t];
      int f0 = Abc_ObjFaninId0(pN), f1 = Abc_ObjFaninId1(pN);
      uint64_t* p = SimF(Abc_ObjId(pN));
      uint64_t* p0 = inTfo[f0] ? SimF(f0) : Sim(f0);
      uint64_t* p1 = inTfo[f1] ? SimF(f1) : Sim(f1);
      uint64_t m0 = Abc_ObjFaninC0(pN) ? ~(uint64_t)0 : 0;
      uint64_t m1 = Abc_ObjFaninC1(pN) ? ~(uint64_t)0 : 0;
      for (int w = 0; w < kSimWords; ++w) p[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
    }
    for (int w = 0; w < kSimWords; ++w) {
      uint64_t diff = 0;
      for (size_t a = 0; a < affected.size(); ++a)
        diff |= Sim(affected[a])[w] ^ SimF(affected[a])[w];
      while (diff) {
        int b = __builtin_ctzll(diff);
        diff &= diff - 1;
        bad[uOf[w * 64 + b]] |= 1u << c;
      }
    }
  }

  // ---- SAT for what simulation could not decide ----
  bool needSat = false;
  for (unsigned u = 0; u < nU && !needSat; ++u) {
    if (!known[u]) needSat = true;
    else if ((bad[u] | (1u << rootVal[u])) != full) needSat = true;
  }
  if (!needSat) {
    for (unsigned u = 0; u < nU; ++u) masks[u] = full & ~bad[u];
    return;
  }

  // Logic needed by the miter.
  std::vector<char> need(nObjs, 0);
  std::vector<int> stack(affected);
  for (int j = 0; j < n; ++j) stack.push_back(cut.leaves[j]);
  for (int j = 0; j < m; ++j) stack.push_back(cut.roots[j]);
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (need[id]) continue;
    need[id] = 1;
    Abc_Obj_t* p = Abc_NtkObj(pNtk_, id);
    if (Abc_ObjIsNode(p)) {
      stack.push_back(Abc_ObjFaninId0(p));
      stack.push_back(Abc_ObjFaninId1(p));
    }
  }

  // CNF of the miter: copy C (original) and copy C' (roots replaced by p).
  sat_solver* s = sat_solver_new();
  int nVars = 0;
  std::vector<int> varC(nObjs, -1), varD(nObjs, -1);
  std::vector<int> varP(m);
  for (int j = 0; j < m; ++j) varP[j] = nVars++;
  {
    int id = Abc_ObjId(Abc_AigConst1(pNtk_));
    varC[id] = varD[id] = nVars++;
    sat_solver_setnvars(s, nVars);
    lit c = Abc_Var2Lit(varC[id], 0);
    sat_solver_addclause(s, &c, &c + 1);
  }
  Abc_NtkForEachCi(pNtk_, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (need[id]) varC[id] = varD[id] = nVars++;
  }
  sat_solver_setnvars(s, nVars);
  Vec_PtrForEachEntry(Abc_Obj_t*, vTopo_, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (!Abc_ObjIsNode(pObj) || !need[id]) continue;
    int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
    int c0 = Abc_ObjFaninC0(pObj), c1 = Abc_ObjFaninC1(pObj);
    varC[id] = nVars++;
    sat_solver_setnvars(s, nVars);
    AddAnd(s, varC[id], Abc_Var2Lit(varC[f0], c0), Abc_Var2Lit(varC[f1], c1));
    if (rootIdx[id] >= 0) {
      varD[id] = varP[rootIdx[id]];
    } else if (inTfo[id]) {
      varD[id] = nVars++;
      sat_solver_setnvars(s, nVars);
      AddAnd(s, varD[id], Abc_Var2Lit(varD[f0], c0), Abc_Var2Lit(varD[f1], c1));
    } else {
      varD[id] = varC[id];
    }
  }
  // mu = OR of the XORs of the affected PO pairs
  std::vector<lit> big;
  int mu = nVars++;
  sat_solver_setnvars(s, nVars);
  big.push_back(Abc_Var2Lit(mu, 1));
  std::sort(affected.begin(), affected.end());
  affected.erase(std::unique(affected.begin(), affected.end()), affected.end());
  for (size_t j = 0; j < affected.size(); ++j) {
    int d = affected[j];
    int x = nVars++;
    sat_solver_setnvars(s, nVars);
    AddXor(s, x, Abc_Var2Lit(varC[d], 0), Abc_Var2Lit(varD[d], 0));
    big.push_back(Abc_Var2Lit(x, 0));
    lit c[2] = {Abc_Var2Lit(mu, 0), Abc_Var2Lit(x, 1)};
    sat_solver_addclause(s, c, c + 2);
  }
  sat_solver_addclause(s, &big[0], &big[0] + big.size());

  std::vector<lit> assump(n + m + 1);
  for (unsigned u = 0; u < nU; ++u) {
    for (int j = 0; j < n; ++j) {
      int bit = (u >> (n - 1 - j)) & 1;
      assump[j] = Abc_Var2Lit(varC[cut.leaves[j]], !bit);
    }
    if (!known[u]) {
      // Question 1: is u produced by some PI assignment?
      int st = sat_solver_solve(s, &assump[0], &assump[0] + n, 0, 0, 0, 0);
      if (st == l_False) continue;  // never produced: A(u) = all
      known[u] = 1;
      unsigned c0 = 0;
      for (int j = 0; j < m; ++j)
        c0 = (c0 << 1) | (unsigned)sat_solver_var_value(s, varC[cut.roots[j]]);
      rootVal[u] = c0;
    }
    // Forcing the roots to their original values changes nothing, so
    // rootVal[u] is always allowed.
    unsigned mask = 0;
    for (unsigned c = 0; c < nC; ++c) {
      if (bad[u] >> c & 1) continue;
      if (c == rootVal[u]) { mask |= 1u << c; continue; }
      // Question 2: can forcing the roots to c be observed under U = u?
      for (int j = 0; j < m; ++j) {
        int bit = (c >> (m - 1 - j)) & 1;
        assump[n + j] = Abc_Var2Lit(varP[j], !bit);
      }
      assump[n + m] = Abc_Var2Lit(mu, 0);
      int st = sat_solver_solve(s, &assump[0], &assump[0] + n + m + 1, 0, 0, 0, 0);
      if (st == l_False) mask |= 1u << c;
    }
    masks[u] = mask;
  }
  sat_solver_delete(s);
}

void Lsv_KLFlex(Abc_Ntk_t* pNtk, int k, int l, int fVerbose, int fAll) {
  std::vector<KLCut> best;
  KLEnumerator enumerator(pNtk, k, l, fAll);
  enumerator.Run(best);
  if (best.empty()) return;
  if (fVerbose)
    printf("max KL cut size = %d, #printed KL cuts = %d\n", best[0].size,
           (int)best.size());

  Vec_Ptr_t* vTopo = Abc_NtkDfs(pNtk, 1);
  FlexSolver solver(pNtk, vTopo);
  std::vector<unsigned> masks;
  for (size_t i = 0; i < best.size(); ++i) {
    const KLCut& cut = best[i];
    solver.Compute(cut, masks);
    for (size_t j = 0; j < cut.roots.size(); ++j)
      printf("%s%d", j ? " " : "", cut.roots[j]);
    printf(":");
    for (size_t j = 0; j < cut.leaves.size(); ++j) printf(" %d", cut.leaves[j]);
    printf(":");
    for (size_t j = 0; j < masks.size(); ++j) printf(" %X", masks[j]);
    if (fAll) printf("  (size %d)", cut.size);
    printf("\n");
  }
  Vec_PtrFree(vTopo);
}

int Lsv_CommandKLFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, fVerbose = 0, fAll = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "avh")) != EOF) {
    switch (c) {
      case 'v':
        fVerbose ^= 1;
        break;
      case 'a':
        fAll ^= 1;
        break;
      default:
        goto usage;
    }
  }
  if (argc - globalUtilOptind != 2) goto usage;
  {
    char *end0, *end1;
    long k = strtol(argv[globalUtilOptind], &end0, 10);
    long l = strtol(argv[globalUtilOptind + 1], &end1, 10);
    if (*end0 != '\0' || *end1 != '\0' || k < 1 || l < 1 || k > 12 || l > 4)
      goto usage;
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "The network is not an AIG; run \"strash\" first.\n");
      return 1;
    }
    Lsv_KLFlex(pNtk, (int)k, (int)l, fVerbose, fAll);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-avh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t-a    : print all KL cuts, not only maximum ones (debug)\n");
  Abc_Print(-2, "\t-v    : print statistics [default = no]\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

}  // namespace

void Lsv_KLFlexInit(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKLFlex, 0);
}
