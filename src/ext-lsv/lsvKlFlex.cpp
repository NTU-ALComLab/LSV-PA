// PA2: maximum KL cuts and their flexibility (command "lsv_kl_flex <k> <l>")
//
// Overview
//   A KL cut (U,V) is identified with its region R = V + interior, i.e. the
//   nodes reached from V without passing U.  Every node of R that has a fanout
//   outside R (or drives a PO) must be a root ("mandatory root"); any other
//   node of R may additionally be chosen as a root without changing U, R or
//   the size |R|.  Hence:
//     1. enumerate the regions R (with |U| <= k and <= l mandatory roots),
//     2. keep the regions of maximum size,
//     3. print every root set V = mandatory(R) + S, S subset of the optional
//        nodes, |V| <= l, together with the flexibility of (U,V) (SAT).
//
//   A region is generated from its mandatory roots v and their leaf sets U_v
//   (U_v is an irredundant k-feasible cut of v, as in PA1).  The roots of a
//   valid region split into groups whose regions are pairwise disjoint and
//   not connected by any edge; each group is a valid region by itself.  So we
//   first enumerate "connected" regions (roots linked by overlapping single
//   root regions; ESU algorithm), then combine disjoint ones.

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/glucose/AbcGlucose.h"

#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>

namespace {

const int KL_MAX_K = 10;  // max number of leaves supported
const int KL_MAX_L = 6;   // max number of roots supported (2^l lanes in 64 bits)

inline int popCount64(uint64_t x) {
  int n = 0;
  while (x) {
    x &= x - 1;
    n++;
  }
  return n;
}

struct KlCut {
  int n;
  uint64_t sig;
  int leaf[KL_MAX_K];
};

inline uint64_t idSig(int id) { return 1ULL << (id & 63); }

// traversal marks: marks[x] == val means "visited in the current traversal"
inline void bumpStamp(std::vector<int>& marks, int& val) {
  if (val == INT_MAX) {
    std::fill(marks.begin(), marks.end(), 0);
    val = 0;
  }
  ++val;
}

// r = a U b, fails if |r| > k
bool cutMerge(const KlCut& a, const KlCut& b, int k, KlCut& r) {
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j == b.n || (i < a.n && a.leaf[i] < b.leaf[j]))
      x = a.leaf[i++];
    else if (i == a.n || b.leaf[j] < a.leaf[i])
      x = b.leaf[j++];
    else {
      x = a.leaf[i];
      i++;
      j++;
    }
    if (n == k) return false;
    r.leaf[n++] = x;
  }
  r.n = n;
  r.sig = a.sig | b.sig;
  return true;
}

// small is a subset of big
bool cutContains(const KlCut& big, const KlCut& small) {
  if (small.n > big.n || (small.sig & ~big.sig)) return false;
  int j = 0;
  for (int i = 0; i < small.n; i++) {
    while (j < big.n && big.leaf[j] < small.leaf[i]) j++;
    if (j == big.n || big.leaf[j] != small.leaf[i]) return false;
    j++;
  }
  return true;
}

bool cutLess(const KlCut& a, const KlCut& b) {
  if (a.n != b.n) return a.n < b.n;
  for (int i = 0; i < a.n; i++)
    if (a.leaf[i] != b.leaf[i]) return a.leaf[i] < b.leaf[i];
  return false;
}

bool cutEqual(const KlCut& a, const KlCut& b) {
  if (a.n != b.n) return false;
  for (int i = 0; i < a.n; i++)
    if (a.leaf[i] != b.leaf[i]) return false;
  return true;
}

// a single root together with one of its cuts
struct Cand {
  int root;
  KlCut cut;
  int regBeg, regLen;  // region (sorted node IDs) in regNodes_
};

// a valid region (connected component or combination of components)
struct Region {
  std::vector<int> roots;   // mandatory roots, sorted
  std::vector<int> leaves;  // sorted
  std::vector<int> nodes;   // region nodes, sorted
  uint64_t leafSig;
};

// a KL cut to be printed
struct KlResult {
  std::vector<int> roots;
  std::vector<int> leaves;
  std::vector<uint64_t> flex;
};

enum { T_NONE = 0, T_PI, T_PO, T_AND, T_CONST };

// Small structurally hashed AIG with constant propagation, used to build the
// SAT queries.  Literal = 2 * node + complement; node 0 is constant 0.
class MiniAig {
 public:
  MiniAig() {
    f0_.push_back(-1);
    f1_.push_back(-1);
  }
  int addInput() {
    f0_.push_back(-1);
    f1_.push_back(-1);
    return 2 * ((int)f0_.size() - 1);
  }
  int And(int a, int b) {
    if (a == 0 || b == 0 || a == (b ^ 1)) return 0;
    if (a == 1 || a == b) return b;
    if (b == 1) return a;
    if (a > b) std::swap(a, b);
    uint64_t key = ((uint64_t)(uint32_t)a << 32) | (uint32_t)b;
    std::unordered_map<uint64_t, int>::iterator it = hash_.find(key);
    if (it != hash_.end()) return 2 * it->second;
    int id = (int)f0_.size();
    f0_.push_back(a);
    f1_.push_back(b);
    hash_.emplace(key, id);
    return 2 * id;
  }
  int Or(int a, int b) { return And(a ^ 1, b ^ 1) ^ 1; }
  int Xor(int a, int b) { return Or(And(a, b ^ 1), And(a ^ 1, b)); }
  int size() const { return (int)f0_.size(); }
  bool isAnd(int id) const { return f0_[id] >= 0; }
  int fanin0(int id) const { return f0_[id]; }
  int fanin1(int id) const { return f1_[id]; }

 private:
  std::vector<int> f0_, f1_;
  std::unordered_map<uint64_t, int> hash_;
};

class KlFlexEngine {
 public:
  KlFlexEngine(Abc_Ntk_t* pNtk, int k, int l, int verbose)
      : ntk_(pNtk), K_(k), L_(l), verbose_(verbose) {}
  void run();

 private:
  // ----- network -----
  Abc_Ntk_t* ntk_;
  int K_, L_;
  int verbose_;
  long long nSatCalls_ = 0;
  long long nEsuNodes_ = 0, nAdjCalls_ = 0, nAdjScanned_ = 0;
  int nObjs_ = 0;
  std::vector<char> type_;
  std::vector<int> fanin0_, fanin1_;
  std::vector<char> compl0_, compl1_;
  std::vector<int> foBeg_, foList_;  // fanouts (CSR)
  std::vector<int> topo_;            // AND nodes, fanins first
  std::vector<int> topoIdx_;         // -1 for non-AND
  std::vector<int> suppN_, supp_;    // up to K PIs of the support of each node

  // ----- cuts and candidates -----
  std::vector<std::vector<KlCut>> cuts_;
  std::vector<Cand> cands_;
  std::vector<int> regNodes_;
  std::vector<int> ncBeg_, ncList_;  // node -> candidates whose region contains it
  std::vector<std::vector<int>> adj_;  // cached neighbors (see computeAdj)
  std::vector<char> adjReady_;
  std::vector<int> adjCachedList_;
  size_t adjCached_ = 0;

  // ----- scratch marks -----
  std::vector<int> stampA_, stampB_;
  int stampAVal_ = 0, stampBVal_ = 0;
  std::vector<int> candStamp_;
  int candStampVal_ = 0;

  // ----- current tuple (phase A) / combination (phase B) -----
  std::vector<int> inR_, inU_;
  std::vector<char> isRoot_;
  std::vector<int> regionList_, leafList_, rootList_;
  std::vector<int> esuBlocked_;

  // ----- flexibility -----
  uint64_t rng_ = 0x9E3779B97F4A7C15ULL;
  std::vector<uint64_t> sim_, simF_;
  std::vector<int> var_, vIdx_, regPiIdx_, litOrig_, litF_;
  std::vector<char> inTfo_;
  std::vector<int> regCone_, regPis_;   // fanin cone of the current leaves
  std::vector<char> produced_;          // per leaf value u
  std::vector<std::vector<char>> witness_;

  // ----- phase B -----
  std::vector<int> order_, posSize_, combStamp_;
  int combStampVal_ = 0;
  std::vector<std::vector<int>> leafComps_, byLeafCount_;

  // ----- results -----
  std::vector<Region> comps_;
  std::vector<std::vector<int>> maxCombos_;
  int best_ = 0;

  // network
  void loadNetwork();
  int fanoutNum(int id) const { return foBeg_[id + 1] - foBeg_[id]; }
  // cuts
  void enumerateCuts();
  void buildCandidates();
  bool inCandRegion(int c, int x) const;
  void computeAdj(int w);
  bool compatible(int a, int b);
  // shared checks
  bool hasExternalFanout(int v) const;
  bool leafHasFreePath(int u);
  bool allLeavesIrredundant();
  bool interiorIsClosed() const;
  // phase A
  bool tupleAdd(int w);
  void tupleUndo(int w, int regSize, int leafSize);
  void recordTuple();
  void esuExtend(std::vector<int>& ext, int seed, int depth);
  void phaseA();
  // phase B
  bool combAdd(int c);
  void combUndo(int c, int leafSize);
  void combDfs(int lastPos, std::vector<int>& chosen, int usedRoots, int curSize);
  void phaseB();
  // flexibility
  uint64_t rand64();
  void collectTfi(const std::vector<int>& starts, std::vector<int>& out);
  void simulateCone(const std::vector<int>& cone);
  void prepareRegion(const std::vector<int>& U);
  std::vector<uint64_t> computeFlex(const std::vector<int>& U,
                                    const std::vector<int>& V);
};

// ---------------------------------------------------------------------------
// network
// ---------------------------------------------------------------------------

void KlFlexEngine::loadNetwork() {
  nObjs_ = Abc_NtkObjNumMax(ntk_);
  type_.assign(nObjs_, T_NONE);
  fanin0_.assign(nObjs_, -1);
  fanin1_.assign(nObjs_, -1);
  compl0_.assign(nObjs_, 0);
  compl1_.assign(nObjs_, 0);
  foBeg_.assign(nObjs_ + 1, 0);

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachObj(ntk_, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (pObj->Type == ABC_OBJ_CONST1) {
      type_[id] = T_CONST;
    } else if (Abc_ObjIsCi(pObj)) {
      type_[id] = T_PI;
    } else if (Abc_ObjIsCo(pObj)) {
      type_[id] = T_PO;
      fanin0_[id] = Abc_ObjFaninId0(pObj);
      compl0_[id] = (char)Abc_ObjFaninC0(pObj);
    } else if (Abc_ObjIsNode(pObj)) {
      if (Abc_ObjFaninNum(pObj) == 2) {
        type_[id] = T_AND;
        fanin0_[id] = Abc_ObjFaninId0(pObj);
        fanin1_[id] = Abc_ObjFaninId1(pObj);
        compl0_[id] = (char)Abc_ObjFaninC0(pObj);
        compl1_[id] = (char)Abc_ObjFaninC1(pObj);
      }
    }
    foBeg_[id + 1] = Abc_ObjFanoutNum(pObj);
  }
  for (int id = 0; id < nObjs_; id++) foBeg_[id + 1] += foBeg_[id];
  foList_.assign(foBeg_[nObjs_], 0);
  Abc_NtkForEachObj(ntk_, pObj, i) {
    int id = Abc_ObjId(pObj);
    for (int j = 0; j < Abc_ObjFanoutNum(pObj); j++)
      foList_[foBeg_[id] + j] = Abc_ObjId(Abc_ObjFanout(pObj, j));
  }

  // topological order of the AND nodes (iterative DFS)
  topoIdx_.assign(nObjs_, -1);
  std::vector<char> state(nObjs_, 0);
  std::vector<std::pair<int, int>> stack;
  for (int id = 0; id < nObjs_; id++) {
    if (type_[id] != T_AND || state[id]) continue;
    state[id] = 1;
    stack.push_back({id, 0});
    while (!stack.empty()) {
      int x = stack.back().first;
      int& st = stack.back().second;
      if (st < 2) {
        int f = st == 0 ? fanin0_[x] : fanin1_[x];
        st++;
        if (type_[f] == T_AND && !state[f]) {
          state[f] = 1;
          stack.push_back({f, 0});
        }
      } else {
        topoIdx_[x] = (int)topo_.size();
        topo_.push_back(x);
        stack.pop_back();
      }
    }
  }

  // support samples: up to K distinct PIs of the support (exact if fewer)
  suppN_.assign(nObjs_, 0);
  supp_.assign((size_t)nObjs_ * K_, 0);
  for (int id = 0; id < nObjs_; id++)
    if (type_[id] == T_PI) {
      suppN_[id] = 1;
      supp_[(size_t)id * K_] = id;
    }
  for (int v : topo_) {
    int* out = &supp_[(size_t)v * K_];
    int n = 0;
    for (int f : {fanin0_[v], fanin1_[v]}) {
      const int* in = &supp_[(size_t)f * K_];
      for (int t = 0; t < suppN_[f] && n < K_; t++) {
        bool dup = false;
        for (int s = 0; s < n; s++)
          if (out[s] == in[t]) {
            dup = true;
            break;
          }
        if (!dup) out[n++] = in[t];
      }
    }
    suppN_[v] = n;
  }

  stampA_.assign(nObjs_, 0);
  stampB_.assign(nObjs_, 0);
  inR_.assign(nObjs_, 0);
  inU_.assign(nObjs_, 0);
  isRoot_.assign(nObjs_, 0);
}

// ---------------------------------------------------------------------------
// cut enumeration (irredundant cuts with at most K leaves, as in PA1)
// ---------------------------------------------------------------------------

void KlFlexEngine::enumerateCuts() {
  cuts_.assign(nObjs_, std::vector<KlCut>());
  for (int id = 0; id < nObjs_; id++) {
    if (type_[id] == T_PI) {
      KlCut c;
      c.n = 1;
      c.leaf[0] = id;
      c.sig = idSig(id);
      cuts_[id].push_back(c);
    } else if (type_[id] == T_CONST) {
      KlCut c;
      c.n = 0;
      c.sig = 0;
      cuts_[id].push_back(c);
    }
  }
  std::vector<KlCut> tmp;
  KlCut r;
  for (int v : topo_) {
    tmp.clear();
    KlCut triv;
    triv.n = 1;
    triv.leaf[0] = v;
    triv.sig = idSig(v);
    tmp.push_back(triv);
    const std::vector<KlCut>& A = cuts_[fanin0_[v]];
    const std::vector<KlCut>& B = cuts_[fanin1_[v]];
    for (const KlCut& a : A)
      for (const KlCut& b : B) {
        if (popCount64(a.sig | b.sig) > K_) continue;
        if (cutMerge(a, b, K_, r)) tmp.push_back(r);
      }
    std::sort(tmp.begin(), tmp.end(), cutLess);
    tmp.erase(std::unique(tmp.begin(), tmp.end(), cutEqual), tmp.end());
    std::vector<KlCut>& out = cuts_[v];
    for (const KlCut& c : tmp) {
      bool dominated = false;
      for (const KlCut& d : out)
        if (d.n < c.n && cutContains(c, d)) {
          dominated = true;
          break;
        }
      if (!dominated) out.push_back(c);
    }
  }
}

void KlFlexEngine::buildCandidates() {
  std::vector<int> reg;
  for (int v : topo_) {
    for (const KlCut& c : cuts_[v]) {
      if (c.n == 1 && c.leaf[0] == v) continue;  // trivial cut
      // region: nodes reached from v without passing the leaves
      bumpStamp(stampA_, stampAVal_);
      for (int t = 0; t < c.n; t++) stampA_[c.leaf[t]] = stampAVal_;
      bumpStamp(stampB_, stampBVal_);
      reg.clear();
      reg.push_back(v);
      stampB_[v] = stampBVal_;
      for (size_t idx = 0; idx < reg.size(); idx++) {
        int x = reg[idx];
        for (int f : {fanin0_[x], fanin1_[x]}) {
          if (stampA_[f] == stampAVal_ || stampB_[f] == stampBVal_) continue;
          stampB_[f] = stampBVal_;
          reg.push_back(f);
        }
      }
      std::sort(reg.begin(), reg.end());
      Cand cand;
      cand.root = v;
      cand.cut = c;
      cand.regBeg = (int)regNodes_.size();
      cand.regLen = (int)reg.size();
      regNodes_.insert(regNodes_.end(), reg.begin(), reg.end());
      cands_.push_back(cand);
    }
  }
  // the cuts are no longer needed
  std::vector<std::vector<KlCut>>().swap(cuts_);

  // node -> candidates containing it in their region
  ncBeg_.assign(nObjs_ + 1, 0);
  for (const Cand& c : cands_)
    for (int t = 0; t < c.regLen; t++) ncBeg_[regNodes_[c.regBeg + t] + 1]++;
  for (int id = 0; id < nObjs_; id++) ncBeg_[id + 1] += ncBeg_[id];
  ncList_.assign(ncBeg_[nObjs_], 0);
  std::vector<int> fill(ncBeg_.begin(), ncBeg_.end() - 1);
  for (int ci = 0; ci < (int)cands_.size(); ci++) {
    const Cand& c = cands_[ci];
    for (int t = 0; t < c.regLen; t++)
      ncList_[fill[regNodes_[c.regBeg + t]]++] = ci;
  }
  adj_.assign(cands_.size(), std::vector<int>());
  adjReady_.assign(cands_.size(), 0);
  candStamp_.assign(cands_.size(), 0);
  esuBlocked_.assign(cands_.size(), 0);
}

bool KlFlexEngine::inCandRegion(int c, int x) const {
  const int* b = &regNodes_[cands_[c].regBeg];
  const int* e = b + cands_[c].regLen;
  return std::binary_search(b, e, x);
}

// necessary conditions for two candidates to appear in one tuple
bool KlFlexEngine::compatible(int a, int b) {
  const Cand& A = cands_[a];
  const Cand& B = cands_[b];
  if (A.root == B.root) return false;
  if (popCount64(A.cut.sig | B.cut.sig) > K_) return false;
  KlCut r;
  if (!cutMerge(A.cut, B.cut, K_, r)) return false;
  for (int t = 0; t < A.cut.n; t++)
    if (inCandRegion(b, A.cut.leaf[t])) return false;
  for (int t = 0; t < B.cut.n; t++)
    if (inCandRegion(a, B.cut.leaf[t])) return false;
  return true;
}

// neighbors: compatible candidates whose region overlaps the region of w
void KlFlexEngine::computeAdj(int w) {
  if (adjReady_[w]) return;
  adjReady_[w] = 1;
  adjCachedList_.push_back(w);
  nAdjCalls_++;
  bumpStamp(candStamp_, candStampVal_);
  candStamp_[w] = candStampVal_;
  const Cand& c = cands_[w];
  std::vector<int>& out = adj_[w];
  for (int t = 0; t < c.regLen; t++) {
    int x = regNodes_[c.regBeg + t];
    for (int q = ncBeg_[x]; q < ncBeg_[x + 1]; q++) {
      int j = ncList_[q];
      nAdjScanned_++;
      if (candStamp_[j] == candStampVal_) continue;
      candStamp_[j] = candStampVal_;
      if (compatible(w, j)) out.push_back(j);
    }
  }
  adjCached_ += out.size();
}

// ---------------------------------------------------------------------------
// checks on the current tuple / combination (inR_, inU_, isRoot_, lists)
// ---------------------------------------------------------------------------

bool KlFlexEngine::hasExternalFanout(int v) const {
  if (fanoutNum(v) == 0) return true;
  for (int q = foBeg_[v]; q < foBeg_[v + 1]; q++)
    if (!inR_[foList_[q]]) return true;  // POs are never in a region
  return false;
}

// (K4): every non-root node of the region has all its fanouts in the region
bool KlFlexEngine::interiorIsClosed() const {
  for (int x : regionList_) {
    if (isRoot_[x]) continue;
    for (int q = foBeg_[x]; q < foBeg_[x + 1]; q++)
      if (!inR_[foList_[q]]) return false;
  }
  return true;
}

// (K3): leaf u has a path to a PI that avoids all other leaves
bool KlFlexEngine::leafHasFreePath(int u) {
  if (type_[u] == T_PI) return true;
  int minTopo = INT_MAX;  // lowest AND leaf other than u
  for (int b : leafList_)
    if (b != u && type_[b] == T_AND) minTopo = std::min(minTopo, topoIdx_[b]);
  bumpStamp(stampA_, stampAVal_);
  std::vector<int> stack;
  stack.push_back(u);
  stampA_[u] = stampAVal_;
  while (!stack.empty()) {
    int x = stack.back();
    stack.pop_back();
    for (int f : {fanin0_[x], fanin1_[x]}) {
      if (stampA_[f] == stampAVal_) continue;
      stampA_[f] = stampAVal_;
      if (inU_[f]) continue;  // blocked by another leaf
      if (type_[f] == T_PI) return true;
      if (type_[f] != T_AND) continue;
      if (topoIdx_[f] < minTopo) {
        // no AND leaf in the fanin cone of f: free iff some support PI is free
        const int* s = &supp_[(size_t)f * K_];
        for (int t = 0; t < suppN_[f]; t++)
          if (!inU_[s[t]]) return true;
        continue;
      }
      stack.push_back(f);
    }
  }
  return false;
}

bool KlFlexEngine::allLeavesIrredundant() {
  for (int u : leafList_)
    if (!leafHasFreePath(u)) return false;
  return true;
}

// ---------------------------------------------------------------------------
// phase A: connected tuples of (root, cut), ESU enumeration
// ---------------------------------------------------------------------------

bool KlFlexEngine::tupleAdd(int w) {
  const Cand& c = cands_[w];
  nEsuNodes_++;
  if (isRoot_[c.root]) return false;
  int newLeaves = 0;
  for (int t = 0; t < c.cut.n; t++) {
    int u = c.cut.leaf[t];
    if (inR_[u]) return false;  // a leaf inside the region
    if (!inU_[u]) newLeaves++;
  }
  if ((int)leafList_.size() + newLeaves > K_) return false;
  for (int t = 0; t < c.regLen; t++)
    if (inU_[regNodes_[c.regBeg + t]]) return false;  // region hits a leaf
  int regSize = (int)regionList_.size(), leafSize = (int)leafList_.size();
  for (int t = 0; t < c.regLen; t++) {
    int x = regNodes_[c.regBeg + t];
    if (inR_[x]++ == 0) regionList_.push_back(x);
  }
  for (int t = 0; t < c.cut.n; t++) {
    int u = c.cut.leaf[t];
    if (inU_[u]++ == 0) leafList_.push_back(u);
  }
  isRoot_[c.root] = 1;
  rootList_.push_back(c.root);
  // every root must stay a mandatory root (fanout leaving the region)
  for (int v : rootList_)
    if (!hasExternalFanout(v)) {
      tupleUndo(w, regSize, leafSize);
      return false;
    }
  return true;
}

void KlFlexEngine::tupleUndo(int w, int regSize, int leafSize) {
  const Cand& c = cands_[w];
  for (int t = 0; t < c.regLen; t++) inR_[regNodes_[c.regBeg + t]]--;
  for (int t = 0; t < c.cut.n; t++) inU_[c.cut.leaf[t]]--;
  regionList_.resize(regSize);
  leafList_.resize(leafSize);
  isRoot_[c.root] = 0;
  rootList_.pop_back();
}

void KlFlexEngine::recordTuple() {
  if (!interiorIsClosed()) return;
  if (!allLeavesIrredundant()) return;
  Region r;
  r.roots = rootList_;
  r.leaves = leafList_;
  r.nodes = regionList_;
  std::sort(r.roots.begin(), r.roots.end());
  std::sort(r.leaves.begin(), r.leaves.end());
  std::sort(r.nodes.begin(), r.nodes.end());
  r.leafSig = 0;
  for (int u : r.leaves) r.leafSig |= idSig(u);
  comps_.push_back(std::move(r));
}

// ESU (Wernicke): every connected set of candidates containing the seed as
// its smallest index is visited exactly once.  Branches violating monotone
// constraints are cut.
void KlFlexEngine::esuExtend(std::vector<int>& ext, int seed, int depth) {
  if (depth == L_) return;
  while (!ext.empty()) {
    int w = ext.back();
    ext.pop_back();
    int regSize = (int)regionList_.size(), leafSize = (int)leafList_.size();
    if (!tupleAdd(w)) continue;
    recordTuple();
    if (depth + 1 < L_) {
      computeAdj(w);
      std::vector<int> ext2(ext);
      for (int u : adj_[w])
        if (u > seed && esuBlocked_[u] == 0) ext2.push_back(u);
      for (int u : adj_[w]) esuBlocked_[u]++;
      esuExtend(ext2, seed, depth + 1);
      for (int u : adj_[w]) esuBlocked_[u]--;
    }
    tupleUndo(w, regSize, leafSize);
  }
}

void KlFlexEngine::phaseA() {
  for (int s = 0; s < (int)cands_.size(); s++) {
    if (!tupleAdd(s)) continue;
    recordTuple();
    if (L_ > 1) {
      computeAdj(s);
      esuBlocked_[s]++;
      std::vector<int> ext;
      for (int u : adj_[s]) {
        esuBlocked_[u]++;
        if (u > s) ext.push_back(u);
      }
      esuExtend(ext, s, 1);
      for (int u : adj_[s]) esuBlocked_[u]--;
      esuBlocked_[s]--;
      // the adjacency of s is never needed again (all later seeds are > s)
      adjCached_ -= adj_[s].size();
      std::vector<int>().swap(adj_[s]);
    }
    tupleUndo(s, 0, 0);
    // bound the memory of the adjacency cache (no traversal is active here)
    if (adjCached_ > ((size_t)1 << 25)) {
      for (int w : adjCachedList_) {
        std::vector<int>().swap(adj_[w]);
        adjReady_[w] = 0;
      }
      adjCachedList_.clear();
      adjCached_ = 0;
    }
  }
}

// ---------------------------------------------------------------------------
// phase B: combine disjoint connected regions, keep the maximum size
// ---------------------------------------------------------------------------

bool KlFlexEngine::combAdd(int c) {
  const Region& R = comps_[c];
  int newLeaves = 0;
  for (int u : R.leaves) {
    if (inR_[u]) return false;
    if (!inU_[u]) newLeaves++;
  }
  if ((int)leafList_.size() + newLeaves > K_) return false;
  for (int x : R.nodes)
    if (inR_[x] || inU_[x]) return false;  // overlap, or region hits a leaf
  for (int x : R.nodes) inR_[x] = 1;
  for (int u : R.leaves)
    if (inU_[u]++ == 0) leafList_.push_back(u);
  return true;
}

void KlFlexEngine::combUndo(int c, int leafSize) {
  const Region& R = comps_[c];
  for (int x : R.nodes) inR_[x] = 0;
  for (int u : R.leaves) inU_[u]--;
  leafList_.resize(leafSize);
}

// Components are visited in order of decreasing size (position = index in
// that order); a combination lists its components by increasing position.
// A component that can join the current combination either shares a leaf
// with it or has at most K - |leaves| leaves, so only those are scanned.
void KlFlexEngine::combDfs(int lastPos, std::vector<int>& chosen, int usedRoots,
                           int curSize) {
  const int remRoots = L_ - usedRoots;
  const int budget = K_ - (int)leafList_.size();
  std::vector<int> cand;
  bumpStamp(combStamp_, combStampVal_);
  auto collect = [&](const std::vector<int>& list) {
    std::vector<int>::const_iterator it =
        std::upper_bound(list.begin(), list.end(), lastPos);
    for (; it != list.end(); ++it) {
      int t = *it;
      if (curSize + remRoots * posSize_[t] < best_) break;  // sizes decrease
      if (combStamp_[t] == combStampVal_) continue;
      combStamp_[t] = combStampVal_;
      cand.push_back(t);
    }
  };
  for (int x : leafList_) collect(leafComps_[x]);
  for (int sN = 1; sN <= budget; sN++) collect(byLeafCount_[sN]);
  std::sort(cand.begin(), cand.end());

  uint64_t curSig = 0;
  for (int u : leafList_) curSig |= idSig(u);
  for (int t : cand) {
    int c = order_[t];
    const Region& R = comps_[c];
    int sz = posSize_[t];
    if (curSize + remRoots * sz < best_) break;
    if ((int)R.roots.size() > remRoots) continue;
    if (popCount64(curSig | R.leafSig) > K_) continue;
    int leafSize = (int)leafList_.size();
    if (!combAdd(c)) continue;
    if (!allLeavesIrredundant()) {
      combUndo(c, leafSize);
      continue;
    }
    chosen.push_back(c);
    int ns = curSize + sz;
    if (ns > best_) {
      best_ = ns;
      maxCombos_.clear();
    }
    if (ns == best_) maxCombos_.push_back(chosen);
    if ((int)R.roots.size() < remRoots)
      combDfs(t, chosen, usedRoots + (int)R.roots.size(), ns);
    chosen.pop_back();
    combUndo(c, leafSize);
  }
}

void KlFlexEngine::phaseB() {
  const int nComps = (int)comps_.size();
  order_.resize(nComps);
  for (int i = 0; i < nComps; i++) order_[i] = i;
  std::stable_sort(order_.begin(), order_.end(), [this](int a, int b) {
    return comps_[a].nodes.size() > comps_[b].nodes.size();
  });
  posSize_.resize(nComps);
  leafComps_.assign(nObjs_, std::vector<int>());
  byLeafCount_.assign(K_ + 1, std::vector<int>());
  for (int t = 0; t < nComps; t++) {
    const Region& R = comps_[order_[t]];
    posSize_[t] = (int)R.nodes.size();
    for (int u : R.leaves) leafComps_[u].push_back(t);
    byLeafCount_[R.leaves.size()].push_back(t);
  }
  combStamp_.assign(nComps, 0);
  best_ = 0;
  maxCombos_.clear();
  std::vector<int> chosen;
  for (int t = 0; t < nComps; t++) {
    int c = order_[t];
    const Region& R = comps_[c];
    if (L_ * posSize_[t] < best_) break;
    combAdd(c);  // a single component is valid by itself
    chosen.assign(1, c);
    if (posSize_[t] > best_) {
      best_ = posSize_[t];
      maxCombos_.clear();
    }
    if (posSize_[t] == best_) maxCombos_.push_back(chosen);
    if ((int)R.roots.size() < L_) combDfs(t, chosen, (int)R.roots.size(), posSize_[t]);
    combUndo(c, 0);
  }
  std::vector<std::vector<int>>().swap(leafComps_);
}

// ---------------------------------------------------------------------------
// flexibility
//   produced(u): some PI assignment gives U = u             (once per region)
//   c in A(u)  : no PI assignment with U = u lets N[V <- c] differ at a PO
//   Simulation (random and witness-guided) cheaply excludes most pairs (u,c);
//   the remaining pairs are decided by SAT (Glucose, incremental with
//   assumptions) on a miter in the spirit of Fig. 2, see computeFlex.
// ---------------------------------------------------------------------------

uint64_t KlFlexEngine::rand64() {
  rng_ ^= rng_ >> 12;
  rng_ ^= rng_ << 25;
  rng_ ^= rng_ >> 27;
  return rng_ * 2685821657736338717ULL;
}

// fanin cone of starts, fanins first
void KlFlexEngine::collectTfi(const std::vector<int>& starts,
                              std::vector<int>& out) {
  bumpStamp(stampA_, stampAVal_);
  std::vector<std::pair<int, int>> stack;
  for (int s : starts) {
    if (stampA_[s] == stampAVal_) continue;
    stampA_[s] = stampAVal_;
    stack.push_back({s, 0});
    while (!stack.empty()) {
      int x = stack.back().first;
      int& st = stack.back().second;
      if (type_[x] == T_AND && st < 2) {
        int f = st == 0 ? fanin0_[x] : fanin1_[x];
        st++;
        if (stampA_[f] != stampAVal_) {
          stampA_[f] = stampAVal_;
          stack.push_back({f, 0});
        }
      } else {
        out.push_back(x);
        stack.pop_back();
      }
    }
  }
}

static void addAndClauses(bmcg_sat_solver* s, int z, int a, int b) {
  int cl[3];
  cl[0] = Abc_LitNot(z);
  cl[1] = a;
  bmcg_sat_solver_addclause(s, cl, 2);
  cl[0] = Abc_LitNot(z);
  cl[1] = b;
  bmcg_sat_solver_addclause(s, cl, 2);
  cl[0] = z;
  cl[1] = Abc_LitNot(a);
  cl[2] = Abc_LitNot(b);
  bmcg_sat_solver_addclause(s, cl, 3);
}

// original values of the cone (sim_ of its PIs must be set)
void KlFlexEngine::simulateCone(const std::vector<int>& cone) {
  for (int x : cone) {
    if (type_[x] == T_AND)
      sim_[x] = (sim_[fanin0_[x]] ^ (compl0_[x] ? ~0ULL : 0ULL)) &
                (sim_[fanin1_[x]] ^ (compl1_[x] ? ~0ULL : 0ULL));
    else if (type_[x] == T_CONST)
      sim_[x] = ~0ULL;
  }
}

// which leaf values u are produced, with a witness (values of the PIs in the
// fanin cone of U) for each produced u
void KlFlexEngine::prepareRegion(const std::vector<int>& U) {
  const int n = (int)U.size(), nU = 1 << n;
  for (int p : regPis_) regPiIdx_[p] = -1;
  regCone_.clear();
  collectTfi(U, regCone_);
  regPis_.clear();
  for (int x : regCone_)
    if (type_[x] == T_PI) {
      regPiIdx_[x] = (int)regPis_.size();
      regPis_.push_back(x);
    }
  produced_.assign(nU, 0);
  witness_.assign(nU, std::vector<char>());
  int nProduced = 0;
  for (int batch = 0; batch < 32 && nProduced < nU; batch++) {
    for (int p : regPis_) sim_[p] = rand64();
    simulateCone(regCone_);
    for (int b = 0; b < 64; b++) {
      int u = 0;
      for (int i = 0; i < n; i++) u = (u << 1) | (int)((sim_[U[i]] >> b) & 1);
      if (produced_[u]) continue;
      produced_[u] = 1;
      nProduced++;
      witness_[u].resize(regPis_.size());
      for (size_t t = 0; t < regPis_.size(); t++)
        witness_[u][t] = (char)((sim_[regPis_[t]] >> b) & 1);
    }
  }
  if (nProduced == nU) return;
  // SAT on the fanin cone of the leaves only
  bmcg_sat_solver* pSat = bmcg_sat_solver_start();
  int nVars = 0;
  for (int x : regCone_) var_[x] = nVars++;
  bmcg_sat_solver_set_nvars(pSat, nVars);
  for (int x : regCone_) {
    if (type_[x] == T_CONST) {
      int l = Abc_Var2Lit(var_[x], 0);
      bmcg_sat_solver_addclause(pSat, &l, 1);
    } else if (type_[x] == T_AND) {
      addAndClauses(pSat, Abc_Var2Lit(var_[x], 0),
                    Abc_Var2Lit(var_[fanin0_[x]], compl0_[x]),
                    Abc_Var2Lit(var_[fanin1_[x]], compl1_[x]));
    }
  }
  std::vector<int> assume(n);
  for (int u = 0; u < nU; u++) {
    if (produced_[u]) continue;
    for (int i = 0; i < n; i++)
      assume[i] = Abc_Var2Lit(var_[U[i]], !((u >> (n - 1 - i)) & 1));
    int st = bmcg_sat_solver_solve(pSat, assume.data(), n);
    nSatCalls_++;
    if (st == GLUCOSE_SAT) {
      produced_[u] = 1;
      witness_[u].resize(regPis_.size());
      for (size_t t = 0; t < regPis_.size(); t++)
        witness_[u][t] = (char)bmcg_sat_solver_read_cex_varvalue(pSat, var_[regPis_[t]]);
    }
  }
  bmcg_sat_solver_stop(pSat);
}

std::vector<uint64_t> KlFlexEngine::computeFlex(const std::vector<int>& U,
                                                const std::vector<int>& V) {
  const int n = (int)U.size(), m = (int)V.size();
  const int nU = 1 << n, nC = 1 << m;
  const uint64_t full = (nC == 64) ? ~0ULL : ((1ULL << nC) - 1);
  std::vector<uint64_t> flex(nU, full);  // unproduced u: everything allowed

  std::vector<int> producedList;
  for (int u = 0; u < nU; u++)
    if (produced_[u]) producedList.push_back(u);
  if (producedList.empty()) return flex;

  // roots and their transitive fanout
  for (int j = 0; j < m; j++) vIdx_[V[j]] = j;
  std::vector<int> tfo(V.begin(), V.end()), affectedPo;
  for (size_t h = 0; h < tfo.size(); h++) {
    int x = tfo[h];
    if (type_[x] != T_AND) continue;
    for (int q = foBeg_[x]; q < foBeg_[x + 1]; q++) {
      int f = foList_[q];
      if (inTfo_[f] || vIdx_[f] >= 0) continue;
      inTfo_[f] = 1;
      tfo.push_back(f);
      if (type_[f] == T_PO) affectedPo.push_back(f);
    }
  }
  auto cleanup = [&]() {
    for (int x : tfo) {
      vIdx_[x] = -1;
      inTfo_[x] = 0;
    }
  };
  if (affectedPo.empty()) {  // the roots are not observable at all
    cleanup();
    return flex;
  }

  // cone needed in copy C
  std::vector<int> starts(U.begin(), U.end()), cone, conePis, tfoCone;
  for (int po : affectedPo) starts.push_back(fanin0_[po]);
  collectTfi(starts, cone);
  for (int x : cone) {
    if (type_[x] == T_PI) conePis.push_back(x);
    if (inTfo_[x] && type_[x] == T_AND) tfoCone.push_back(x);
  }

  std::vector<uint64_t> excluded(nU, 0);
  std::vector<int> c0(nU, -1);  // original root values
  auto forcedVal = [&](int y) -> uint64_t {
    return (vIdx_[y] >= 0 || inTfo_[y]) ? simF_[y] : sim_[y];
  };
  // simulate 64 patterns (sim_ of the cone PIs must be set)
  auto runBatch = [&]() {
    simulateCone(cone);
    int uOf[64];
    for (int b = 0; b < 64; b++) {
      int u = 0;
      for (int i = 0; i < n; i++) u = (u << 1) | (int)((sim_[U[i]] >> b) & 1);
      uOf[b] = u;
      if (c0[u] < 0) {
        int c = 0;
        for (int j = 0; j < m; j++) c = (c << 1) | (int)((sim_[V[j]] >> b) & 1);
        c0[u] = c;
      }
    }
    for (int c = 0; c < nC; c++) {
      for (int j = 0; j < m; j++)
        simF_[V[j]] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
      for (int x : tfoCone) {
        if (vIdx_[x] >= 0) continue;
        simF_[x] = (forcedVal(fanin0_[x]) ^ (compl0_[x] ? ~0ULL : 0ULL)) &
                   (forcedVal(fanin1_[x]) ^ (compl1_[x] ? ~0ULL : 0ULL));
      }
      uint64_t diff = 0;
      for (int po : affectedPo) {
        int d = fanin0_[po];
        diff |= forcedVal(d) ^ sim_[d];
      }
      while (diff) {
        int b = 0;
        while (!((diff >> b) & 1)) b++;
        excluded[uOf[b]] |= 1ULL << c;
        diff &= diff - 1;
      }
    }
  };
  // lane b of a witness-guided batch gets the leaf support of a produced u;
  // the other PIs are random (randomRest) or kept as set by the caller
  int witnessRound = 0;
  auto witnessBatch = [&](bool randomRest) {
    if (randomRest)
      for (int p : conePis) sim_[p] = rand64();
    for (int b = 0; b < 64; b++) {
      int u = producedList[(witnessRound * 64 + b) % producedList.size()];
      const std::vector<char>& w = witness_[u];
      for (size_t t = 0; t < regPis_.size(); t++) {
        int p = regPis_[t];
        sim_[p] = (sim_[p] & ~(1ULL << b)) | ((uint64_t)w[t] << b);
      }
    }
    witnessRound++;
    runBatch();
  };
  auto randomBatch = [&]() {
    for (int p : conePis) sim_[p] = rand64();
    runBatch();
  };
  auto numExcluded = [&]() {
    int cnt = 0;
    for (int u : producedList) cnt += popCount64(excluded[u]);
    return cnt;
  };
  auto anyPairOpen = [&]() {
    for (int u : producedList)
      if (c0[u] < 0 || (full & ~excluded[u] & ~(1ULL << c0[u]))) return true;
    return false;
  };
  // every produced u gets lanes first (so that c0(u) is known), then random
  // and witness-guided batches alternate until all pairs are decided, or no
  // new pair was excluded for a while (the rest is then left to SAT)
  const int nFirst = std::max(2, (int)(producedList.size() + 63) / 64);
  for (int i = 0; i < nFirst; i++) witnessBatch(true);
  const int kMaxBatches = 1024, kStall = 256;
  int lastCount = numExcluded(), lastProgress = 0;
  for (int i = 0; i < kMaxBatches && anyPairOpen(); i++) {
    if (i & 1)
      witnessBatch(true);
    else
      randomBatch();
    int cnt = numExcluded();
    if (cnt != lastCount) {
      lastCount = cnt;
      lastProgress = i;
    } else if (i - lastProgress >= kStall) {
      break;
    }
  }

  std::vector<uint64_t> undecided(nU, 0);
  bool anyUndecided = false;
  for (int u : producedList) {
    undecided[u] = full & ~excluded[u] & ~(1ULL << c0[u]);
    if (undecided[u]) anyUndecided = true;
  }

  if (anyUndecided) {
    // For U(x) = u the roots carry c0(u), so Z(x) = Z_{V<-c0(u)}(x): the query
    // "c not in A(u)" compares two copies of the fanout of V whose roots are
    // the constants c and c0(u).  Built in one strashed AIG, the copies share
    // all logic the difference does not reach, and differences that are
    // masked locally vanish by constant propagation.
    MiniAig aig;
    for (int x : cone) {
      if (type_[x] == T_PI)
        litOrig_[x] = aig.addInput();
      else if (type_[x] == T_CONST)
        litOrig_[x] = 1;
      else if (type_[x] == T_AND)
        litOrig_[x] = aig.And(litOrig_[fanin0_[x]] ^ compl0_[x],
                              litOrig_[fanin1_[x]] ^ compl1_[x]);
    }
    std::vector<std::vector<int>> poLits(nC);  // PO drivers of N[V <- c]
    auto copyFor = [&](int c) -> const std::vector<int>& {
      std::vector<int>& out = poLits[c];
      if (!out.empty()) return out;
      for (int j = 0; j < m; j++) litF_[V[j]] = (c >> (m - 1 - j)) & 1;
      auto get = [&](int y) {
        return (vIdx_[y] >= 0 || inTfo_[y]) ? litF_[y] : litOrig_[y];
      };
      for (int x : tfoCone)
        if (vIdx_[x] < 0)
          litF_[x] = aig.And(get(fanin0_[x]) ^ compl0_[x], get(fanin1_[x]) ^ compl1_[x]);
      for (int po : affectedPo) out.push_back(get(fanin0_[po]));
      return out;
    };
    std::vector<int> muCache(nC * nC, -1);
    auto muFor = [&](int c, int cp) {
      int& mu = muCache[c * nC + cp];
      if (mu >= 0) return mu;
      const std::vector<int>& A = copyFor(c);
      const std::vector<int>& B = copyFor(cp);
      mu = 0;
      for (size_t t = 0; t < A.size(); t++) mu = aig.Or(mu, aig.Xor(A[t], B[t]));
      return mu;
    };

    bmcg_sat_solver* pSat = bmcg_sat_solver_start();
    std::vector<char> encoded;
    std::vector<int> stack;
    {
      int l = 1;  // node 0 is constant 0
      bmcg_sat_solver_addclause(pSat, &l, 1);
    }
    auto encode = [&](int lit) {  // Tseitin clauses for the cone of lit
      if ((int)encoded.size() < aig.size()) encoded.resize(aig.size(), 0);
      stack.push_back(lit >> 1);
      while (!stack.empty()) {
        int id = stack.back();
        if (encoded[id] || !aig.isAnd(id)) {
          encoded[id] = 1;
          stack.pop_back();
          continue;
        }
        int a = aig.fanin0(id) >> 1, b = aig.fanin1(id) >> 1;
        if (!encoded[a] || !encoded[b]) {
          if (!encoded[a]) stack.push_back(a);
          if (!encoded[b]) stack.push_back(b);
          continue;
        }
        addAndClauses(pSat, 2 * id, aig.fanin0(id), aig.fanin1(id));
        encoded[id] = 1;
        stack.pop_back();
      }
    };

    std::vector<int> assume;
    for (int u : producedList) {
      for (int c = 0; c < nC; c++) {
        if (!((undecided[u] >> c) & 1) || ((excluded[u] >> c) & 1)) continue;
        int mu = muFor(c, c0[u]);
        if (mu == 0) continue;  // structurally identical: c is allowed
        assume.clear();
        for (int i = 0; i < n; i++) {
          int l = litOrig_[U[i]] ^ !((u >> (n - 1 - i)) & 1);
          encode(l);
          assume.push_back(l);
        }
        encode(mu);
        assume.push_back(mu);
        bmcg_sat_solver_set_nvars(pSat, aig.size());
        int st = bmcg_sat_solver_solve(pSat, assume.data(), (int)assume.size());
        nSatCalls_++;
        if (st != GLUCOSE_SAT) continue;  // UNSAT: c is allowed
        // the model distinguishes c; simulate it with the other non-leaf PIs
        // random, then reuse its non-leaf PIs as context for every produced u
        std::vector<uint64_t> model(conePis.size());
        for (size_t t = 0; t < conePis.size(); t++)
          model[t] = bmcg_sat_solver_read_cex_varvalue(pSat, litOrig_[conePis[t]] >> 1)
                         ? ~0ULL
                         : 0ULL;
        for (size_t t = 0; t < conePis.size(); t++)
          sim_[conePis[t]] =
              regPiIdx_[conePis[t]] >= 0 ? model[t] : (rand64() & ~1ULL) | (model[t] & 1);
        runBatch();
        excluded[u] |= 1ULL << c;
        for (size_t t = 0; t < conePis.size(); t++) sim_[conePis[t]] = model[t];
        witnessBatch(false);
      }
    }
    bmcg_sat_solver_stop(pSat);
  }
  for (int u : producedList) flex[u] = full & ~excluded[u];
  cleanup();
  return flex;
}

// ---------------------------------------------------------------------------
// driver
// ---------------------------------------------------------------------------

void KlFlexEngine::run() {
  abctime t0 = Abc_Clock();
  loadNetwork();
  enumerateCuts();
  size_t nCuts = 0;
  for (const std::vector<KlCut>& v : cuts_) nCuts += v.size();
  abctime t1 = Abc_Clock();
  if (verbose_)
    fprintf(stderr, "[kl] cuts=%zu (%.2f s)\n", nCuts, 1.0 * (t1 - t0) / CLOCKS_PER_SEC);
  buildCandidates();
  abctime t2 = Abc_Clock();
  if (verbose_)
    fprintf(stderr, "[kl] cands=%zu regNodes=%zu (%.2f s)\n", cands_.size(),
            regNodes_.size(), 1.0 * (t2 - t1) / CLOCKS_PER_SEC);
  phaseA();
  abctime t3 = Abc_Clock();
  if (verbose_)
    fprintf(stderr, "[kl] comps=%zu (%.2f s) esuNodes=%lld adjCalls=%lld adjScanned=%lld\n",
            comps_.size(), 1.0 * (t3 - t2) / CLOCKS_PER_SEC, nEsuNodes_, nAdjCalls_,
            nAdjScanned_);
  phaseB();
  abctime t4 = Abc_Clock();
  if (verbose_)
    fprintf(stderr, "[kl] best=%d maxRegions=%zu (%.2f s)\n", best_, maxCombos_.size(),
            1.0 * (t4 - t3) / CLOCKS_PER_SEC);
  if (best_ == 0 || maxCombos_.empty()) return;

  // release enumeration data before the SAT phase
  std::vector<Cand>().swap(cands_);
  std::vector<int>().swap(regNodes_);
  std::vector<int>().swap(ncList_);
  std::vector<std::vector<int>>().swap(adj_);
  sim_.assign(nObjs_, 0);
  simF_.assign(nObjs_, 0);
  var_.assign(nObjs_, -1);
  litOrig_.assign(nObjs_, 0);
  litF_.assign(nObjs_, 0);
  vIdx_.assign(nObjs_, -1);
  inTfo_.assign(nObjs_, 0);
  regPiIdx_.assign(nObjs_, -1);
  regPis_.clear();

  std::vector<KlResult> results;
  for (const std::vector<int>& combo : maxCombos_) {
    std::vector<int> M, U, R;
    for (int c : combo) {
      const Region& r = comps_[c];
      M.insert(M.end(), r.roots.begin(), r.roots.end());
      U.insert(U.end(), r.leaves.begin(), r.leaves.end());
      R.insert(R.end(), r.nodes.begin(), r.nodes.end());
    }
    std::sort(M.begin(), M.end());
    std::sort(U.begin(), U.end());
    U.erase(std::unique(U.begin(), U.end()), U.end());
    std::sort(R.begin(), R.end());
    std::vector<int> optional;
    std::set_difference(R.begin(), R.end(), M.begin(), M.end(),
                        std::back_inserter(optional));
    // The optional roots S fan out only inside the region and the mandatory
    // roots M are forced as well, so the POs of N[V <- c] depend only on the
    // values c gives to M: A_V(u) = { c | c restricted to M is in A_M(u) }.
    prepareRegion(U);
    std::vector<uint64_t> flexM = computeFlex(U, M);
    // every V = M + S with S a subset of the optional nodes and |V| <= L
    int maxExtra = std::min(L_ - (int)M.size(), (int)optional.size());
    std::vector<int> pick;
    for (int e = 0; e <= maxExtra; e++) {
      pick.assign(e, 0);
      for (int i = 0; i < e; i++) pick[i] = i;
      while (true) {
        KlResult res;
        res.leaves = U;
        res.roots = M;
        for (int i = 0; i < e; i++) res.roots.push_back(optional[pick[i]]);
        std::sort(res.roots.begin(), res.roots.end());
        const int m = (int)res.roots.size(), mM = (int)M.size();
        std::vector<int> shift(mM);  // bit position (from LSB) of M[j] in c
        for (int j = 0, i = 0; i < m; i++)
          if (j < mM && res.roots[i] == M[j]) shift[j++] = m - 1 - i;
        res.flex.assign(flexM.size(), 0);
        for (size_t u = 0; u < flexM.size(); u++)
          for (int c = 0; c < (1 << m); c++) {
            int cM = 0;
            for (int j = 0; j < mM; j++) cM = (cM << 1) | ((c >> shift[j]) & 1);
            if ((flexM[u] >> cM) & 1) res.flex[u] |= 1ULL << c;
          }
        results.push_back(std::move(res));
        // next combination
        int i = e - 1;
        while (i >= 0 && pick[i] == (int)optional.size() - e + i) i--;
        if (i < 0) break;
        pick[i]++;
        for (int t = i + 1; t < e; t++) pick[t] = pick[t - 1] + 1;
      }
    }
  }
  std::sort(results.begin(), results.end(),
            [](const KlResult& a, const KlResult& b) {
              if (a.roots != b.roots) return a.roots < b.roots;
              return a.leaves < b.leaves;
            });
  for (const KlResult& res : results) {
    for (size_t i = 0; i < res.roots.size(); i++)
      printf(i ? " %d" : "%d", res.roots[i]);
    printf(":");
    for (int u : res.leaves) printf(" %d", u);
    printf(":");
    for (uint64_t f : res.flex) printf(" %llX", (unsigned long long)f);
    printf("\n");
  }
  fflush(stdout);
  if (verbose_)
    fprintf(stderr, "[kl] results=%zu satCalls=%lld flex time %.2f\n", results.size(),
            nSatCalls_, 1.0 * (Abc_Clock() - t4) / CLOCKS_PER_SEC);
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l, verbose = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "vh")) != EOF) {
    switch (c) {
      case 'v':
        verbose ^= 1;
        break;
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) {
    Abc_Print(-1, "Missing or extra arguments.\n");
    goto usage;
  }
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > KL_MAX_K) {
    Abc_Print(-1, "k must be between 1 and %d.\n", KL_MAX_K);
    return 1;
  }
  if (l < 1 || l > KL_MAX_L) {
    Abc_Print(-1, "l must be between 1 and %d.\n", KL_MAX_L);
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Network is not an AIG (run \"strash\").\n");
    return 1;
  }
  {
    KlFlexEngine engine(pNtk, k, l, verbose);
    engine.run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-vh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts (at most k leaves, at most l roots)\n");
  Abc_Print(-2, "\t        of the AIG and the flexibility of each of them\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
