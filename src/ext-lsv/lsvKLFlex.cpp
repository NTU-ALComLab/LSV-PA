// lsv_kl_flex: enumerate maximum KL cuts of an AIG and compute their flexibility.
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver.h"
#include "proof/fraig/fraig.h"
#include "base/io/ioAbc.h"

#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iterator>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
int Abc_NtkMiterProve(Abc_Ntk_t** ppNtk, void* pPars);
}

int Lsv_CommandKLFlex(Abc_Frame_t* pAbc, int argc, char** argv);

namespace {

typedef std::vector<int> IntVec;

struct KLCut {
  IntVec V;  // roots, ascending IDs
  IntVec U;  // leaves, ascending IDs
  int size;  // |V| + |interior|
};

// ---------------------------------------------------------------------------
// Cut enumeration with dominance pruning.
// A leaf set of a KL cut restricted to one root is an irredundant cut of that
// root, hence never dominated; removing dominated cuts is therefore safe.
// ---------------------------------------------------------------------------

// Merges two sorted cuts; returns false as soon as the union exceeds k leaves.
bool MergeCut(const IntVec& a, const IntVec& b, int k, IntVec& out) {
  out.clear();
  size_t i = 0, j = 0;
  while (i < a.size() || j < b.size()) {
    if (j == b.size() || (i < a.size() && a[i] < b[j])) out.push_back(a[i++]);
    else if (i == a.size() || b[j] < a[i]) out.push_back(b[j++]);
    else { out.push_back(a[i++]); j++; }
    if ((int)out.size() > k) return false;
  }
  return true;
}

uint64_t CutSign(const IntVec& cut) {
  uint64_t s = 0;
  for (int x : cut) s |= 1ULL << (x & 63);
  return s;
}

// True if sorted set a is a subset of sorted set b.
bool IsSubset(const IntVec& a, const IntVec& b) {
  return std::includes(b.begin(), b.end(), a.begin(), a.end());
}

// cuts[id] holds every non-dominated k-feasible cut of node id (trivial cut first).
void EnumerateCuts(Abc_Ntk_t* pNtk, int k, std::vector<std::vector<IntVec>>& cuts) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  cuts.assign(nObjs, {});
  std::vector<std::vector<uint64_t>> signs(nObjs);
  Abc_Obj_t* pObj;
  int i;
  // The constant node is never a leaf; a path ending at it does not reach a PI.
  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  cuts[constId] = {IntVec()};
  signs[constId] = {0};
  Abc_NtkForEachPi(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    cuts[id] = {{id}};
    signs[id] = {CutSign(cuts[id][0])};
  }
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 0);
  IntVec tmp;
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    if (!Abc_ObjIsNode(pObj)) continue;
    int id = Abc_ObjId(pObj);
    int id0 = Abc_ObjFaninId0(pObj), id1 = Abc_ObjFaninId1(pObj);
    std::vector<IntVec> cand;
    std::vector<uint64_t> candSign;
    for (size_t a = 0; a < cuts[id0].size(); a++) {
      for (size_t b = 0; b < cuts[id1].size(); b++) {
        uint64_t s = signs[id0][a] | signs[id1][b];
        if (__builtin_popcountll(s) > k) continue;
        if (!MergeCut(cuts[id0][a], cuts[id1][b], k, tmp)) continue;
        cand.push_back(tmp);
        candSign.push_back(s);
      }
    }
    // Sort by size so a dominating (smaller) cut is seen before the cuts it dominates.
    std::vector<int> order(cand.size());
    for (size_t t = 0; t < order.size(); t++) order[t] = (int)t;
    std::sort(order.begin(), order.end(), [&](int x, int y) {
      if (cand[x].size() != cand[y].size()) return cand[x].size() < cand[y].size();
      return cand[x] < cand[y];
    });
    cuts[id].push_back({id});
    signs[id].push_back(CutSign(cuts[id][0]));
    size_t firstNontrivial = 1;
    for (int t : order) {
      bool dominated = false;
      for (size_t q = firstNontrivial; q < cuts[id].size() && !dominated; q++) {
        if ((signs[id][q] & ~candSign[t]) != 0) continue;
        if (IsSubset(cuts[id][q], cand[t])) dominated = true;  // also removes duplicates
      }
      if (dominated) continue;
      cuts[id].push_back(cand[t]);
      signs[id].push_back(candSign[t]);
    }
  }
  Vec_PtrFree(vNodes);
}

// ---------------------------------------------------------------------------
// KL cut checker: (K1)-(K4).
// ---------------------------------------------------------------------------
class KLChecker {
 public:
  explicit KLChecker(Abc_Ntk_t* pNtk) : pNtk_(pNtk) {
    int n = Abc_NtkObjNumMax(pNtk);
    inU_.assign(n, 0);
    inV_.assign(n, 0);
    seen_.assign(n, 0);
    inner_.assign(n, 0);
    seen2_.assign(n, 0);
  }

  // Returns true and sets *pSize if (U, V) is a KL cut. U and V must be sorted.
  bool Check(const IntVec& V, const IntVec& U, int* pSize) {
    ++epoch_;
    for (int u : U) inU_[u] = epoch_;
    for (int v : V) {
      if (inU_[v] == epoch_) return false;  // (K1) U and V disjoint
      inV_[v] = epoch_;
    }
    // (K2): traverse from V towards the PIs, stopping at U.
    interior_.clear();
    stack_.clear();
    int nLeavesReached = 0;
    for (int v : V) {
      seen_[v] = epoch_;
      stack_.push_back(v);
    }
    while (!stack_.empty()) {
      int w = stack_.back();
      stack_.pop_back();
      if (inU_[w] == epoch_) {
        nLeavesReached++;
        continue;
      }
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, w);
      if (Abc_ObjIsCi(pObj)) return false;  // reached a PI that is not a leaf
      if (!Abc_ObjIsNode(pObj)) continue;   // constant node
      if (inV_[w] != epoch_) {
        interior_.push_back(w);
        inner_[w] = epoch_;
      }
      for (int j = 0; j < 2; j++) {
        int f = Abc_ObjFaninId(pObj, j);
        if (seen_[f] != epoch_) {
          seen_[f] = epoch_;
          stack_.push_back(f);
        }
      }
    }
    // (K3a): every leaf is reached from a root without passing another leaf.
    if (nLeavesReached != (int)U.size()) return false;
    // (K4): interior fanouts stay inside the cut; no interior node drives a PO.
    for (int w : interior_) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, w);
      Abc_Obj_t* pFo;
      int j;
      Abc_ObjForEachFanout(pObj, pFo, j) {
        if (Abc_ObjIsCo(pFo)) return false;
        int f = Abc_ObjId(pFo);
        if (inner_[f] != epoch_ && inV_[f] != epoch_) return false;
      }
    }
    // (K3b): every leaf has a path to a PI avoiding the other leaves.
    for (int u : U) {
      if (!LeafReachesPi(u)) return false;
    }
    *pSize = (int)V.size() + (int)interior_.size();
    return true;
  }

 private:
  bool LeafReachesPi(int u) {
    Abc_Obj_t* pU = Abc_NtkObj(pNtk_, u);
    if (Abc_ObjIsCi(pU)) return true;
    ++epoch2_;
    stack2_.clear();
    for (int j = 0; j < 2; j++) {
      int f = Abc_ObjFaninId(pU, j);
      if (inU_[f] == epoch_ || seen2_[f] == epoch2_) continue;
      seen2_[f] = epoch2_;
      stack2_.push_back(f);
    }
    while (!stack2_.empty()) {
      int w = stack2_.back();
      stack2_.pop_back();
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, w);
      if (Abc_ObjIsCi(pObj)) return true;
      if (!Abc_ObjIsNode(pObj)) continue;
      for (int j = 0; j < 2; j++) {
        int f = Abc_ObjFaninId(pObj, j);
        if (inU_[f] == epoch_ || seen2_[f] == epoch2_) continue;
        seen2_[f] = epoch2_;
        stack2_.push_back(f);
      }
    }
    return false;
  }

  Abc_Ntk_t* pNtk_;
  int epoch_ = 0, epoch2_ = 0;
  IntVec inU_, inV_, seen_, inner_, seen2_;
  IntVec stack_, stack2_, interior_;
};

// ---------------------------------------------------------------------------
// Step 1: enumerate KL cuts by combining per-root cuts.
// ---------------------------------------------------------------------------
class KLEnumerator {
 public:
  KLEnumerator(Abc_Ntk_t* pNtk, int k, int l, bool fAll)
      : pNtk_(pNtk), k_(k), l_(l), fAll_(fAll), checker_(pNtk) {}

  void Run(std::vector<KLCut>& result) {
    EnumerateCuts(pNtk_, k_, cuts_);
    Abc_Obj_t* pObj;
    int i;
    Abc_AigForEachAnd(pNtk_, pObj, i) ands_.push_back(Abc_ObjId(pObj));
    std::sort(ands_.begin(), ands_.end());
    IntVec roots, leaves;
    Recurse(0, roots, leaves);
    result.swap(found_);
  }

 private:
  void Recurse(size_t start, IntVec& roots, IntVec& leaves) {
    if ((int)roots.size() == l_) return;
    IntVec merged;
    for (size_t r = start; r < ands_.size(); r++) {
      int v = ands_[r];
      if (std::binary_search(leaves.begin(), leaves.end(), v)) continue;  // v already a leaf
      const std::vector<IntVec>& cv = cuts_[v];
      for (size_t c = 1; c < cv.size(); c++) {  // skip the trivial cut {v}
        if (!MergeCut(leaves, cv[c], k_, merged)) continue;
        bool hitsRoot = false;
        for (int x : roots) {
          if (std::binary_search(merged.begin(), merged.end(), x)) { hitsRoot = true; break; }
        }
        if (hitsRoot) continue;  // adding roots never removes leaves
        roots.push_back(v);
        Evaluate(roots, merged);
        IntVec saved = merged;
        Recurse(r + 1, roots, saved);
        roots.pop_back();
      }
    }
  }

  void Evaluate(const IntVec& V, const IntVec& U) {
    if (!seen_.insert(std::make_pair(V, U)).second) return;
    int size;
    if (!checker_.Check(V, U, &size)) return;
    if (!fAll_) {
      if (size < best_) return;
      if (size > best_) {
        best_ = size;
        found_.clear();
      }
    }
    found_.push_back({V, U, size});
  }

  Abc_Ntk_t* pNtk_;
  int k_, l_;
  bool fAll_;
  int best_ = 0;
  KLChecker checker_;
  std::vector<std::vector<IntVec>> cuts_;
  IntVec ands_;
  std::set<std::pair<IntVec, IntVec>> seen_;
  std::vector<KLCut> found_;
};

// Brute force (debug only): every V of size <= l and every U of size <= k.
void BruteForceKL(Abc_Ntk_t* pNtk, int k, int l, std::vector<KLCut>& result) {
  KLChecker checker(pNtk);
  IntVec ands, cands;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) cands.push_back(Abc_ObjId(pObj));
  Abc_AigForEachAnd(pNtk, pObj, i) {
    ands.push_back(Abc_ObjId(pObj));
    cands.push_back(Abc_ObjId(pObj));
  }
  std::sort(ands.begin(), ands.end());
  std::sort(cands.begin(), cands.end());
  IntVec V, U;
  // Enumerates subsets of `pool` (ascending) of size <= limit, calling f on each non-empty one.
  std::function<void(const IntVec&, size_t, int, IntVec&, const std::function<void()>&)> subsets =
      [&](const IntVec& pool, size_t start, int limit, IntVec& cur, const std::function<void()>& f) {
        if (!cur.empty()) f();
        if ((int)cur.size() == limit) return;
        for (size_t t = start; t < pool.size(); t++) {
          cur.push_back(pool[t]);
          subsets(pool, t + 1, limit, cur, f);
          cur.pop_back();
        }
      };
  subsets(ands, 0, l, V, [&]() {
    subsets(cands, 0, k, U, [&]() {
      int size;
      if (checker.Check(V, U, &size)) result.push_back({V, U, size});
    });
  });
}

// ---------------------------------------------------------------------------
// Step 2: flexibility.
// ---------------------------------------------------------------------------

// Root values c0(u) from the local truth tables of the cut (V is a function of U by (K2)).
uint64_t CutTT(Abc_Obj_t* pObj, std::unordered_map<int, uint64_t>& memo) {
  int id = Abc_ObjId(pObj);
  auto it = memo.find(id);
  if (it != memo.end()) return it->second;
  if (!Abc_ObjIsNode(pObj)) return memo[id] = ~0ULL;  // constant-1 node
  uint64_t a = CutTT(Abc_ObjFanin0(pObj), memo), b = CutTT(Abc_ObjFanin1(pObj), memo);
  if (Abc_ObjFaninC0(pObj)) a = ~a;
  if (Abc_ObjFaninC1(pObj)) b = ~b;
  return memo[id] = a & b;
}

void OriginalRootValues(Abc_Ntk_t* pNtk, const KLCut& cut, std::vector<unsigned>& c0) {
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  std::unordered_map<int, uint64_t> memo;
  for (int j = 0; j < n; j++) {
    uint64_t tt = 0;
    for (int u = 0; u < (1 << n); u++)
      if ((u >> (n - 1 - j)) & 1) tt |= 1ULL << u;
    memo[cut.U[j]] = tt;
  }
  c0.assign(1u << n, 0);
  for (int j = 0; j < m; j++) {
    uint64_t tt = CutTT(Abc_NtkObj(pNtk, cut.V[j]), memo);
    for (int u = 0; u < (1 << n); u++)
      if ((tt >> u) & 1) c0[u] |= 1u << (m - 1 - j);
  }
}

const std::vector<int>& TopoIndex(Abc_Ntk_t* pNtk, std::vector<int>** ppOrder);
struct FlexStats {
  long long corrProved = 0, winCalls = 0, winProved = 0, fullCalls = 0, proveCalls = 0, guided = 0, simDecided = 0;
  double winTime = 0, fullTime = 0, simTime = 0;
} g_fs;

// CNF encoder selection (KL_CNF=simple|fast|map; default below).
Cnf_Dat_t* DeriveCnf(Aig_Man_t* pAig, int nOutputs) {
  static int s_mode = -1;
  if (s_mode < 0) {
    const char* e = getenv("KL_CNF");
    s_mode = !e ? 2 : !strcmp(e, "simple") ? 1 : !strcmp(e, "map") ? 0 : 2;
  }
  if (s_mode == 1) return Cnf_DeriveSimple(pAig, nOutputs);
  if (s_mode == 2) return Cnf_DeriveFast(pAig, nOutputs);
  return Cnf_Derive(pAig, nOutputs);
}

// Relevant region of a cut, computed locally (no O(|N|) pass per cut):
// tfo = TFO(V) (roots included), poDrv = drivers of the POs it reaches,
// rel = AND nodes in the TFI of poDrv u U u V. Everything is topologically sorted.
struct Region {
  std::vector<int> tfo, rel, poDrv;
  std::vector<int>* pTfoMark = nullptr;  // tfoMark[id] == epoch <=> id in TFO(V)
  int epoch = 0;
  bool InTfo(int id) const { return (*pTfoMark)[id] == epoch; }
};

void ComputeRegion(Abc_Ntk_t* pNtk, const KLCut& cut, Region& rg) {
  static std::vector<int> s_tfo, s_rel, s_po;
  static int s_ep = 0;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  if ((int)s_tfo.size() < nObjs) { s_tfo.assign(nObjs, 0); s_rel.assign(nObjs, 0); s_po.assign(nObjs, 0); }
  int ep = ++s_ep;
  const std::vector<int>& idx = TopoIndex(pNtk, nullptr);
  auto byTopo = [&](int x, int y) { return idx[x] < idx[y]; };
  rg.tfo.clear(); rg.rel.clear(); rg.poDrv.clear();
  std::vector<int> st(cut.V.begin(), cut.V.end());
  for (int v : cut.V) s_tfo[v] = ep;
  while (!st.empty()) {
    int w = st.back();
    st.pop_back();
    rg.tfo.push_back(w);
    Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
    Abc_Obj_t* pFo;
    int j;
    Abc_ObjForEachFanout(p, pFo, j) {
      if (Abc_ObjIsCo(pFo)) {
        if (s_po[w] != ep) { s_po[w] = ep; rg.poDrv.push_back(w); }
        continue;
      }
      int f = Abc_ObjId(pFo);
      if (Abc_ObjIsNode(pFo) && s_tfo[f] != ep) { s_tfo[f] = ep; st.push_back(f); }
    }
  }
  std::sort(rg.tfo.begin(), rg.tfo.end(), byTopo);
  st.assign(rg.poDrv.begin(), rg.poDrv.end());
  st.insert(st.end(), cut.U.begin(), cut.U.end());
  st.insert(st.end(), cut.V.begin(), cut.V.end());
  while (!st.empty()) {
    int w = st.back();
    st.pop_back();
    if (s_rel[w] == ep) continue;
    s_rel[w] = ep;
    Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
    if (!Abc_ObjIsNode(p)) continue;
    rg.rel.push_back(w);
    st.push_back(Abc_ObjFaninId0(p));
    st.push_back(Abc_ObjFaninId1(p));
  }
  std::sort(rg.rel.begin(), rg.rel.end(), byTopo);
  rg.pTfoMark = &s_tfo;
  rg.epoch = ep;
}

// Bit-parallel simulator for one cut on its region: original values (ref) and
// values with the roots forced to c (alt, recomputed on TFO(V) only).
class CutSim {
 public:
  static const int W = 8;  // 512 patterns per batch
  CutSim(Abc_Ntk_t* pNtk, const KLCut& cut, const Region& rg) : pNtk_(pNtk), cut_(cut), rg_(rg) {
    n_ = (int)cut.U.size();
    m_ = (int)cut.V.size();
    size_t need = (size_t)Abc_NtkObjNumMax(pNtk) * W;
    if (s_ref.size() < need) { s_ref.assign(need, 0); s_alt.assign(need, 0); }
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachPi(pNtk, pObj, i) pis_.push_back(Abc_ObjId(pObj));
    constId_ = Abc_ObjId(Abc_AigConst1(pNtk));
  }
  int NumPis() const { return (int)pis_.size(); }
  // piWords[i * W + w]: pattern words of PI i. Records witnesses and reached leaf values.
  void Run(const std::vector<uint64_t>& piWords, std::vector<unsigned>& bad, std::vector<char>& reached) {
    uint64_t* ref = s_ref.data();
    uint64_t* alt = s_alt.data();
    for (int w = 0; w < W; w++) ref[(size_t)constId_ * W + w] = ~0ULL;
    for (size_t i = 0; i < pis_.size(); i++)
      for (int w = 0; w < W; w++) ref[(size_t)pis_[i] * W + w] = piWords[i * W + w];
    for (int id : rg_.rel) {
      Abc_Obj_t* p = Abc_NtkObj(pNtk_, id);
      const uint64_t* a = &ref[(size_t)Abc_ObjFaninId0(p) * W];
      const uint64_t* b = &ref[(size_t)Abc_ObjFaninId1(p) * W];
      uint64_t ca = Abc_ObjFaninC0(p) ? ~0ULL : 0, cb = Abc_ObjFaninC1(p) ? ~0ULL : 0;
      uint64_t* o = &ref[(size_t)id * W];
      for (int w = 0; w < W; w++) o[w] = (a[w] ^ ca) & (b[w] ^ cb);
    }
    for (int w = 0; w < W; w++)
      for (unsigned u = 0; u < (1u << n_); u++) {
        if (reached[u] == 1) continue;
        uint64_t hit = ~0ULL;
        for (int j = 0; j < n_; j++) {
          uint64_t v = ref[(size_t)cut_.U[j] * W + w];
          hit &= ((u >> (n_ - 1 - j)) & 1) ? v : ~v;
        }
        if (hit) reached[u] = 1;
      }
    for (unsigned c = 0; c < (1u << m_); c++) {
      for (int id : rg_.tfo) {
        uint64_t* o = &alt[(size_t)id * W];
        auto itV = std::lower_bound(cut_.V.begin(), cut_.V.end(), id);
        if (itV != cut_.V.end() && *itV == id) {
          int j = (int)(itV - cut_.V.begin());
          uint64_t v = ((c >> (m_ - 1 - j)) & 1) ? ~0ULL : 0;
          for (int w = 0; w < W; w++) o[w] = v;
          continue;
        }
        Abc_Obj_t* p = Abc_NtkObj(pNtk_, id);
        int f0 = Abc_ObjFaninId0(p), f1 = Abc_ObjFaninId1(p);
        const uint64_t* a = rg_.InTfo(f0) ? &alt[(size_t)f0 * W] : &ref[(size_t)f0 * W];
        const uint64_t* b = rg_.InTfo(f1) ? &alt[(size_t)f1 * W] : &ref[(size_t)f1 * W];
        uint64_t ca = Abc_ObjFaninC0(p) ? ~0ULL : 0, cb = Abc_ObjFaninC1(p) ? ~0ULL : 0;
        for (int w = 0; w < W; w++) o[w] = (a[w] ^ ca) & (b[w] ^ cb);
      }
      for (int w = 0; w < W; w++) {
        uint64_t diff = 0;
        for (int d : rg_.poDrv) diff |= ref[(size_t)d * W + w] ^ alt[(size_t)d * W + w];
        while (diff) {
          int b = __builtin_ctzll(diff);
          diff &= diff - 1;
          unsigned u = 0;
          for (int j = 0; j < n_; j++) u = (u << 1) | (unsigned)((ref[(size_t)cut_.U[j] * W + w] >> b) & 1);
          bad[u] |= 1u << c;
        }
      }
    }
  }

 private:
  static std::vector<uint64_t> s_ref, s_alt;
  Abc_Ntk_t* pNtk_;
  const KLCut& cut_;
  const Region& rg_;
  int n_, m_, constId_;
  std::vector<int> pis_;
};
std::vector<uint64_t> CutSim::s_ref, CutSim::s_alt;

uint64_t XorShift(uint64_t& s) {
  s ^= s << 13; s ^= s >> 7; s ^= s << 17;
  return s;
}

// Random simulation: bad[u] gets bit c for a witness x with U(x) = u and
// Z_{V<-c}(x) != Z(x); reached[u] = 1 when some pattern produces u.
void SimWitnesses(CutSim& sim, const KLCut& cut, int nRounds, std::vector<unsigned>& bad,
                  std::vector<char>& reached) {
  uint64_t seed = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)cut.V[0] << 20) ^ (uint64_t)cut.U[0];
  std::vector<uint64_t> words((size_t)sim.NumPis() * CutSim::W);
  for (int r = 0; r < nRounds; r++) {
    for (auto& x : words) x = XorShift(seed);
    sim.Run(words, bad, reached);
  }
}

// SAT on the cone of U only. reach[u] (-1 unknown) is decided; for every u with
// guide[u] set, up to nModels distinct assignments of the support PIs of U with
// U = u are returned in models[u] (one char per PI, -1 outside the support).
// Reachability results are cached per leaf set.
void ReachBySat(Abc_Ntk_t* pNtk, const IntVec& U, std::vector<char>& reach, long long* pnSat,
                const std::vector<char>* guide = nullptr, int nModels = 0,
                std::vector<std::vector<std::vector<signed char>>>* models = nullptr) {
  static Abc_Ntk_t* s_pNtk = nullptr;
  static std::map<IntVec, std::vector<char>> s_cache;
  if (s_pNtk != pNtk) { s_cache.clear(); s_pNtk = pNtk; }
  int n = (int)U.size();
  auto it = s_cache.find(U);
  if (it != s_cache.end())
    for (unsigned u = 0; u < (1u << n); u++) if (it->second[u] >= 0) reach[u] = it->second[u];
  bool need = false;
  for (unsigned u = 0; u < (1u << n); u++) if (reach[u] < 0 || (guide && (*guide)[u])) need = true;
  if (!need) return;
  Vec_Ptr_t* vRoots = Vec_PtrAlloc(n);
  for (int x : U) Vec_PtrPush(vRoots, Abc_NtkObj(pNtk, x));
  Abc_Ntk_t* pCone = Abc_NtkCreateConeArray(pNtk, vRoots, 1);
  Vec_PtrFree(vRoots);
  // Support PIs of U (same PI order in the cone, all CIs are kept).
  std::vector<char> inSupp(Abc_NtkPiNum(pNtk), 0);
  std::vector<int> piIndex(Abc_NtkObjNumMax(pNtk), -1);
  {
    Abc_Obj_t* pPi;
    int ii;
    Abc_NtkForEachPi(pNtk, pPi, ii) piIndex[Abc_ObjId(pPi)] = ii;
    std::vector<char> seen(Abc_NtkObjNumMax(pNtk), 0);
    std::vector<int> st(U.begin(), U.end());
    while (!st.empty()) {
      int w = st.back();
      st.pop_back();
      if (seen[w]) continue;
      seen[w] = 1;
      Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
      if (Abc_ObjIsCi(p)) { inSupp[piIndex[w]] = 1; continue; }
      if (!Abc_ObjIsNode(p)) continue;
      st.push_back(Abc_ObjFaninId0(p));
      st.push_back(Abc_ObjFaninId1(p));
    }
  }
  Aig_Man_t* pAig = Abc_NtkToDar(pCone, 0, 0);
  Cnf_Dat_t* pCnf = DeriveCnf(pAig, Aig_ManCoNum(pAig));
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
  int nPis = Abc_NtkPiNum(pNtk);
  std::vector<lit> lits(n), block;
  for (unsigned u = 0; u < (1u << n); u++) {
    bool wantModels = guide && (*guide)[u] && models;
    if (reach[u] >= 0 && !wantModels) continue;
    if (pSat == nullptr) { reach[u] = 0; continue; }
    for (int j = 0; j < n; j++)
      lits[j] = Abc_Var2Lit(pCnf->pVarNums[Aig_ManCo(pAig, j)->Id], !((u >> (n - 1 - j)) & 1));
    for (int k = 0; k < std::max(1, wantModels ? nModels : 1); k++) {
      int status = sat_solver_solve(pSat, lits.data(), lits.data() + n, 0, 0, 0, 0);
      if (pnSat) (*pnSat)++;
      if (reach[u] < 0) reach[u] = (status == l_True) ? 1 : 0;
      if (status != l_True || !wantModels) break;
      // Record the support assignment and block it (an x-class gives a single u).
      std::vector<signed char> mdl(nPis, -1);
      block.clear();
      for (int i = 0; i < nPis; i++) {
        if (!inSupp[i]) continue;
        int var = pCnf->pVarNums[Aig_ManCi(pAig, i)->Id];
        if (var < 0) continue;
        int val = sat_solver_var_value(pSat, var);
        mdl[i] = (signed char)val;
        block.push_back(Abc_Var2Lit(var, val));
      }
      (*models)[u].push_back(mdl);
      if (block.empty() || !sat_solver_addclause(pSat, block.data(), block.data() + block.size())) break;
    }
  }
  if (pSat) sat_solver_delete(pSat);
  Cnf_DataFree(pCnf);
  Aig_ManStop(pAig);
  Abc_NtkDelete(pCone);
  if (!guide) s_cache[U] = reach;
}

// Topological index of every node (cached per network).
const std::vector<int>& TopoIndex(Abc_Ntk_t* pNtk, std::vector<int>** ppOrder) {
  static Abc_Ntk_t* s_p = nullptr;
  static std::vector<int> s_idx, s_order;
  if (s_p != pNtk || (int)s_idx.size() != Abc_NtkObjNumMax(pNtk)) {
    s_p = pNtk;
    s_idx.assign(Abc_NtkObjNumMax(pNtk), -1);
    s_order.clear();
    Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 0);
    Abc_Obj_t* pObj;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
      if (!Abc_ObjIsNode(pObj)) continue;
      s_idx[Abc_ObjId(pObj)] = (int)s_order.size();
      s_order.push_back(Abc_ObjId(pObj));
    }
    Vec_PtrFree(vNodes);
  }
  if (ppOrder) *ppOrder = &s_order;
  return s_idx;
}

// TFO of the roots (roots included) in topological order.
void CutTfo(Abc_Ntk_t* pNtk, const KLCut& cut, std::vector<int>& tfo, std::vector<char>& inTfo) {
  std::vector<int>* pOrder;
  const std::vector<int>& idx = TopoIndex(pNtk, &pOrder);
  inTfo.assign(Abc_NtkObjNumMax(pNtk), 0);
  tfo.clear();
  int first = INT_MAX;
  for (int v : cut.V) { inTfo[v] = 1; first = std::min(first, idx[v]); }
  for (size_t t = (size_t)first; t < pOrder->size(); t++) {
    int id = (*pOrder)[t];
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    if (inTfo[id] || inTfo[Abc_ObjFaninId0(p)] || inTfo[Abc_ObjFaninId1(p)]) {
      inTfo[id] = 1;
      tfo.push_back(id);
    }
  }
}

// Window ODC proof (sound for "allowed"): copies A/B of the first `limit` TFO
// nodes with roots tied to c0 (copy A, the original value under U = u) and to c
// (copy B); side inputs are free variables shared by both copies, which
// over-approximates the network. If no window output can differ, c is in A(u).
bool WindowAllowed(Abc_Ntk_t* pNtk, const KLCut& cut, const std::vector<int>& tfo, size_t limit,
                   unsigned c0u, unsigned c, long long nConf, unsigned u = 0, int depth = 0) {
  int m = (int)cut.V.size(), n = (int)cut.U.size();
  const std::vector<int>& idx = TopoIndex(pNtk, nullptr);
  int last = -1;
  for (int v : cut.V) last = std::max(last, idx[v]);
  size_t nWin = std::min(limit, tfo.size());
  if (nWin == 0 || idx[tfo[nWin - 1]] < last) return false;  // window must contain every root
  int maxIdx = idx[tfo[nWin - 1]];
  auto inWin = [&](int id) { return idx[id] >= 0 && idx[id] <= maxIdx && std::binary_search(tfo.begin(), tfo.begin() + nWin, id, [&](int a, int b) { return idx[a] < idx[b]; }); };
  Abc_Ntk_t* pW = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = (Abc_Aig_t*)pW->pManFunc;
  Abc_Obj_t* pConst1 = Abc_AigConst1(pW);
  std::unordered_map<int, Abc_Obj_t*> mapA, mapB;
  auto rootBit = [&](int id, unsigned val) -> int {
    auto it = std::lower_bound(cut.V.begin(), cut.V.end(), id);
    if (it == cut.V.end() || *it != id) return -1;
    return (int)((val >> (m - 1 - (int)(it - cut.V.begin()))) & 1);
  };
  auto get = [&](int f, bool copyB) -> Abc_Obj_t* {
    int b = rootBit(f, copyB ? c : c0u);
    if (b >= 0) return Abc_ObjNotCond(pConst1, !b);
    auto& mp = copyB ? mapB : mapA;
    auto it = mp.find(f);
    if (it != mp.end()) return it->second;
    // Side input (outside TFO(V), identical in both copies): expanded through its
    // fanin cone for `depth` levels; leaves become the constants u (exact under
    // U(x) = u); anything deeper is a free variable (over-approximation).
    std::function<Abc_Obj_t*(int, int)> side = [&](int g, int d) -> Abc_Obj_t* {
      auto itS = mapA.find(g);
      if (itS != mapA.end()) return itS->second;
      Abc_Obj_t* pG = Abc_NtkObj(pNtk, g);
      Abc_Obj_t* r;
      auto itU = std::lower_bound(cut.U.begin(), cut.U.end(), g);
      if (Abc_AigNodeIsConst(pG)) r = pConst1;
      else if (depth > 0 && itU != cut.U.end() && *itU == g)
        r = Abc_ObjNotCond(pConst1, !((u >> (n - 1 - (int)(itU - cut.U.begin()))) & 1));
      else if (d <= 0 || !Abc_ObjIsNode(pG)) r = Abc_NtkCreatePi(pW);
      else
        r = Abc_AigAnd(pMan, Abc_ObjNotCond(side(Abc_ObjFaninId0(pG), d - 1), Abc_ObjFaninC0(pG)),
                       Abc_ObjNotCond(side(Abc_ObjFaninId1(pG), d - 1), Abc_ObjFaninC1(pG)));
      mapA[g] = mapB[g] = r;
      return r;
    };
    return side(f, depth);
  };
  Abc_Obj_t* pOut = Abc_ObjNot(pConst1);
  for (size_t t = 0; t < nWin; t++) {
    int id = tfo[t];
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    if (rootBit(id, 0) < 0) {
      int f0 = Abc_ObjFaninId0(p), f1 = Abc_ObjFaninId1(p);
      Abc_Obj_t* a = Abc_AigAnd(pMan, Abc_ObjNotCond(get(f0, false), Abc_ObjFaninC0(p)),
                                Abc_ObjNotCond(get(f1, false), Abc_ObjFaninC1(p)));
      Abc_Obj_t* b = Abc_AigAnd(pMan, Abc_ObjNotCond(get(f0, true), Abc_ObjFaninC0(p)),
                                Abc_ObjNotCond(get(f1, true), Abc_ObjFaninC1(p)));
      mapA[id] = a;
      mapB[id] = b;
    }
    // Window outputs: nodes with a fanout outside the window (or a PO).
    Abc_Obj_t* pFo;
    int j;
    bool leaves = false;
    Abc_ObjForEachFanout(p, pFo, j) {
      if (Abc_ObjIsCo(pFo) || !inWin(Abc_ObjId(pFo))) { leaves = true; break; }
    }
    if (leaves) pOut = Abc_AigOr(pMan, pOut, Abc_AigXor(pMan, get(id, false), get(id, true)));
  }
  bool proved = false;
  if (Abc_ObjRegular(pOut) == pConst1) {
    proved = Abc_ObjIsComplement(pOut);  // constant 0: nothing observable
  } else {
    Abc_ObjAddFanin(Abc_NtkCreatePo(pW), pOut);
    Abc_NtkAddDummyPiNames(pW);
    Abc_NtkAddDummyPoNames(pW);
    Abc_AigCleanup(pMan);
    Aig_Man_t* pAig = Abc_NtkToDar(pW, 0, 0);
    Cnf_Dat_t* pCnf = DeriveCnf(pAig, 0);  // asserts the output
    sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
    if (pSat == nullptr) proved = true;
    else {
      int st = sat_solver_solve(pSat, nullptr, nullptr, nConf, 0, 0, 0);
      proved = (st == l_False);
      sat_solver_delete(pSat);
    }
    Cnf_DataFree(pCnf);
    Aig_ManStop(pAig);
  }
  Abc_NtkDelete(pW);
  return proved;
}

// Builds the miter of Fig. 2 on the cut's region. PIs: [X..., p_1..p_m];
// POs: [mu, u_1..u_n]. Only POs reached from V can differ.
Abc_Ntk_t* BuildMiter(Abc_Ntk_t* pNtk, const KLCut& cut, const Region& rg) {
  static std::vector<Abc_Obj_t*> s_C, s_D;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  if ((int)s_C.size() < nObjs) { s_C.assign(nObjs, nullptr); s_D.assign(nObjs, nullptr); }
  Abc_Ntk_t* pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
  Abc_Obj_t* pObj;
  int i;
  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  s_C[constId] = s_D[constId] = Abc_AigConst1(pNew);
  Abc_NtkForEachPi(pNtk, pObj, i) s_C[Abc_ObjId(pObj)] = s_D[Abc_ObjId(pObj)] = Abc_NtkCreatePi(pNew);
  std::vector<Abc_Obj_t*> pVars;
  for (size_t j = 0; j < cut.V.size(); j++) pVars.push_back(Abc_NtkCreatePi(pNew));
  for (int id : rg.rel) {
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    int f0 = Abc_ObjFaninId0(p), f1 = Abc_ObjFaninId1(p);
    s_C[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(s_C[f0], Abc_ObjFaninC0(p)), Abc_ObjNotCond(s_C[f1], Abc_ObjFaninC1(p)));
    auto it = std::lower_bound(cut.V.begin(), cut.V.end(), id);
    if (it != cut.V.end() && *it == id) s_D[id] = pVars[it - cut.V.begin()];  // root -> free PI in C'
    else if (!rg.InTfo(id)) s_D[id] = s_C[id];
    else s_D[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(s_D[f0], Abc_ObjFaninC0(p)), Abc_ObjNotCond(s_D[f1], Abc_ObjFaninC1(p)));
  }
  Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(pNew));
  Abc_NtkForEachPo(pNtk, pObj, i) {
    int f = Abc_ObjFaninId0(pObj);
    if (!rg.InTfo(f)) continue;  // identical in both copies
    int c = Abc_ObjFaninC0(pObj);
    pMu = Abc_AigOr(pMan, pMu, Abc_AigXor(pMan, Abc_ObjNotCond(s_C[f], c), Abc_ObjNotCond(s_D[f], c)));
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), pMu);
  for (int u : cut.U) Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), s_C[u]);
  Abc_NtkAddDummyPiNames(pNew);
  Abc_NtkAddDummyPoNames(pNew);
  return pNew;
}

// Exact miter for a fixed leaf value u (Fig. 2 specialised to U = u).
// Copy C: leaves replaced by the constants u (exact under U(x) = u); copy C':
// roots are PIs p (cConst < 0) or the constant cConst, nodes outside TFO(V)
// shared with C; copy R: the unsubstituted cone of U for the constraint.
// Single output: mu AND (U_R == u). It is 0 for p = c iff c is in A(u).
Abc_Ntk_t* BuildUMiter(Abc_Ntk_t* pNtk, const KLCut& cut, const std::vector<char>& inTfo,
                       unsigned u, int cConst) {
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  int nObjs = Abc_NtkObjNumMax(pNtk);
  Abc_Ntk_t* pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNew);
  std::vector<Abc_Obj_t*> mapC(nObjs, nullptr), mapD(nObjs, nullptr), mapR(nObjs, nullptr);
  std::vector<int> uBit(nObjs, -1), vIdx(nObjs, -1);
  for (int j = 0; j < n; j++) uBit[cut.U[j]] = (int)((u >> (n - 1 - j)) & 1);
  for (int j = 0; j < m; j++) vIdx[cut.V[j]] = j;
  // TFI of U (only these nodes need the R copy).
  std::vector<char> inTfiU(nObjs, 0);
  {
    std::vector<int> st(cut.U.begin(), cut.U.end());
    while (!st.empty()) {
      int w = st.back();
      st.pop_back();
      if (inTfiU[w]) continue;
      inTfiU[w] = 1;
      Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
      if (!Abc_ObjIsNode(p)) continue;
      st.push_back(Abc_ObjFaninId0(p));
      st.push_back(Abc_ObjFaninId1(p));
    }
  }
  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  mapC[constId] = mapD[constId] = mapR[constId] = pConst1;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) {
    Abc_Obj_t* pPi = Abc_NtkCreatePi(pNew);
    int id = Abc_ObjId(pObj);
    mapR[id] = mapD[id] = pPi;
    mapC[id] = uBit[id] >= 0 ? Abc_ObjNotCond(pConst1, !uBit[id]) : pPi;
    if (uBit[id] >= 0 && !inTfo[id]) mapD[id] = mapC[id];
  }
  std::vector<Abc_Obj_t*> pVars(m, nullptr);
  for (int j = 0; j < m; j++)
    pVars[j] = cConst < 0 ? Abc_NtkCreatePi(pNew) : Abc_ObjNotCond(pConst1, !((cConst >> (m - 1 - j)) & 1));
  std::vector<int>* pOrder;
  TopoIndex(pNtk, &pOrder);
  for (int id : *pOrder) {
    Abc_Obj_t* p = Abc_NtkObj(pNtk, id);
    int f0 = Abc_ObjFaninId0(p), f1 = Abc_ObjFaninId1(p);
    int c0 = Abc_ObjFaninC0(p), c1 = Abc_ObjFaninC1(p);
    if (inTfiU[id])
      mapR[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(mapR[f0], c0), Abc_ObjNotCond(mapR[f1], c1));
    if (uBit[id] >= 0) mapC[id] = Abc_ObjNotCond(pConst1, !uBit[id]);
    else mapC[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(mapC[f0], c0), Abc_ObjNotCond(mapC[f1], c1));
    if (vIdx[id] >= 0) mapD[id] = pVars[vIdx[id]];
    else if (!inTfo[id]) mapD[id] = mapC[id];
    else mapD[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(mapD[f0], c0), Abc_ObjNotCond(mapD[f1], c1));
  }
  Abc_Obj_t* pOut = Abc_ObjNot(pConst1);
  Abc_NtkForEachPo(pNtk, pObj, i) {
    int f = Abc_ObjFaninId0(pObj), cc = Abc_ObjFaninC0(pObj);
    pOut = Abc_AigOr(pMan, pOut, Abc_AigXor(pMan, Abc_ObjNotCond(mapC[f], cc), Abc_ObjNotCond(mapD[f], cc)));
  }
  for (int j = 0; j < n; j++)
    pOut = Abc_AigAnd(pMan, pOut, Abc_ObjNotCond(mapR[cut.U[j]], !((u >> (n - 1 - j)) & 1)));
  Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), pOut);
  Abc_NtkAddDummyPiNames(pNew);
  Abc_NtkAddDummyPoNames(pNew);
  Abc_AigCleanup(pMan);
  return pNew;
}

// Hard query: rewriting + fraiging + SAT (ABC "prove") on the constant-c miter,
// then an unbounded call on the per-u solver. Returns 1 if c is in A(u).
int ProveQuery(Abc_Ntk_t* pNtk, const KLCut& cut, const std::vector<char>& inTfo, unsigned u,
               unsigned c, sat_solver* pSat, std::vector<lit>& lits) {
  if (!getenv("KL_NO_PROVE")) {
    Abc_Ntk_t* pQ = BuildUMiter(pNtk, cut, inTfo, u, (int)c);
    if (getenv("KL_DUMP")) {
      static int s_nDump = 0;
      char name[512];
      snprintf(name, sizeof(name), "%s_%d.aig", getenv("KL_DUMP"), s_nDump++);
      Io_Write(pQ, name, IO_FILE_AIGER);
      fprintf(stderr, "[dump] %s V0=%d u=%u c=%u\n", name, cut.V[0], u, c);
    }
    Prove_Params_t params;
    Prove_ParamsSetDefault(&params);
    params.nItersMax = 5;
    int ret = Abc_NtkMiterProve(&pQ, &params);
    Abc_NtkDelete(pQ);
    if (ret == 1) return 1;
    if (ret == 0) return 0;
  }
  int status = sat_solver_solve(pSat, lits.data(), lits.data() + lits.size(), 0, 0, 0, 0);
  return status == l_False ? 1 : 0;
}

// masks[u] = bit mask of A(u) over the 2^m root values.
// c0(u) is always allowed; simulation witnesses exclude values; SAT decides the rest.
// Incremental solver on the miter of Fig. 2 (built on first use).
struct MiterSolver {
  Abc_Ntk_t* pMiter = nullptr;
  Aig_Man_t* pAig = nullptr;
  Cnf_Dat_t* pCnf = nullptr;
  sat_solver* pSat = nullptr;
  bool trivial = false;  // CNF trivially UNSAT: every query UNSAT
  IntVec varP, varU, varX;
  int varMu = -1;
  void Build(Abc_Ntk_t* pNtk, const KLCut& cut, const Region& rg) {
    int n = (int)cut.U.size(), m = (int)cut.V.size(), nPis = Abc_NtkPiNum(pNtk);
    pMiter = BuildMiter(pNtk, cut, rg);
    pAig = Abc_NtkToDar(pMiter, 0, 0);
    pCnf = DeriveCnf(pAig, Aig_ManCoNum(pAig));
    pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
    if (!pSat) { trivial = true; return; }
    varP.resize(m);
    varU.resize(n);
    varX.resize(nPis);
    for (int j = 0; j < m; j++) varP[j] = pCnf->pVarNums[Aig_ManCi(pAig, nPis + j)->Id];
    for (int i = 0; i < nPis; i++) varX[i] = pCnf->pVarNums[Aig_ManCi(pAig, i)->Id];
    varMu = pCnf->pVarNums[Aig_ManCo(pAig, 0)->Id];
    for (int j = 0; j < n; j++) varU[j] = pCnf->pVarNums[Aig_ManCo(pAig, 1 + j)->Id];
  }
  // l_True: c is observable for u (witness in the model); l_False: c in A(u).
  int Query(unsigned u, unsigned c, long long nConf, std::vector<lit>& lits) {
    if (trivial) return l_False;
    int n = (int)varU.size(), m = (int)varP.size();
    lits.resize(n + m + 1);
    for (int j = 0; j < n; j++) lits[j] = Abc_Var2Lit(varU[j], !((u >> (n - 1 - j)) & 1));
    for (int j = 0; j < m; j++) lits[n + j] = Abc_Var2Lit(varP[j], !((c >> (m - 1 - j)) & 1));
    lits[n + m] = Abc_Var2Lit(varMu, 0);
    return sat_solver_solve(pSat, lits.data(), lits.data() + n + m + 1, nConf, 0, 0, 0);
  }
  ~MiterSolver() {
    if (pSat) sat_solver_delete(pSat);
    if (pCnf) Cnf_DataFree(pCnf);
    if (pAig) Aig_ManStop(pAig);
    if (pMiter) Abc_NtkDelete(pMiter);
  }
};

// masks[u] = bit mask of A(u) over the 2^m root values.
// Pipeline: c0(u) allowed; random simulation; reachability (SDC); cheap SAT on the
// incremental miter (its counterexamples are re-simulated with small perturbations);
// window ODC proofs; guided simulation; full SAT with the prover fallback.
void FlexBySat(Abc_Ntk_t* pNtk, const KLCut& cut, std::vector<unsigned>& masks, bool fFilter,
               long long* pnSat) {
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  int nPis = Abc_NtkPiNum(pNtk);
  unsigned full = (1u << (1 << m)) - 1;
  std::vector<unsigned> c0(1u << n, 0), bad(1u << n, 0);
  std::vector<char> reach(1u << n, 1);
  std::unique_ptr<CutSim> sim;
  Region rg;
  ComputeRegion(pNtk, cut, rg);
  if (fFilter) {
    OriginalRootValues(pNtk, cut, c0);
    sim.reset(new CutSim(pNtk, cut, rg));
    reach.assign(1u << n, -1);  // -1: unknown
    SimWitnesses(*sim, cut, 4, bad, reach);
    ReachBySat(pNtk, cut.U, reach, pnSat);
  }
  // known[u]: values already decided; masks[u]: current answer (undecided = allowed).
  std::vector<unsigned> known(1u << n);
  auto pending = [&]() {
    for (unsigned u = 0; u < (1u << n); u++) if ((known[u] & full) != full) return true;
    return false;
  };
  auto absorbBad = [&]() {
    for (unsigned u = 0; u < (1u << n); u++) {
      known[u] |= bad[u];
      masks[u] = full & ~bad[u];
    }
  };
  masks.assign(1u << n, 0);
  for (unsigned u = 0; u < (1u << n); u++) {
    known[u] = bad[u] | (fFilter ? (1u << c0[u]) : 0u);
    if (!reach[u]) known[u] = full;  // satisfiability don't care: A(u) = B^m
    masks[u] = full & ~bad[u];
  }
  if (!pending()) return;

  MiterSolver ms;
  ms.Build(pNtk, cut, rg);
  std::vector<lit> lits;
  std::vector<char> dummy(1u << n, 1);
  uint64_t seed = 0xA0761D6478BD642FULL ^ (uint64_t)cut.V[0];
  long long nConfFinal = getenv("KL_CONF") ? atoll(getenv("KL_CONF")) : 20000;
  // Decide one pair with a conflict budget; returns true when decided.
  auto decide = [&](unsigned u, unsigned c, long long nConf) {
    abctime clkQ = Abc_Clock();
    g_fs.fullCalls++;
    int st = ms.Query(u, c, nConf, lits);
    if (pnSat) (*pnSat)++;
    g_fs.fullTime += 1.0 * (Abc_Clock() - clkQ) / CLOCKS_PER_SEC;
    if (getenv("KL_DEBUG_SAT"))
      fprintf(stderr, "[sat] V0=%d u=%u c=%u -> %s %.2fs\n", cut.V[0], u, c,
              st == l_True ? "SAT" : st == l_False ? "UNSAT" : "UNDEF",
              1.0 * (Abc_Clock() - clkQ) / CLOCKS_PER_SEC);
    if (st == l_False) { known[u] |= 1u << c; return true; }
    if (st != l_True) return false;
    bad[u] |= 1u << c;
    known[u] |= 1u << c;
    masks[u] &= ~(1u << c);
    if (sim) {  // re-simulate the counterexample with ~3% of the PIs flipped
      std::vector<uint64_t> words((size_t)sim->NumPis() * CutSim::W);
      for (int i = 0; i < sim->NumPis(); i++) {
        uint64_t v = (ms.varX[i] >= 0 && sat_solver_var_value(ms.pSat, ms.varX[i])) ? ~0ULL : 0ULL;
        for (int w = 0; w < CutSim::W; w++) {
          uint64_t flip = XorShift(seed) & XorShift(seed) & XorShift(seed) & XorShift(seed) & XorShift(seed);
          words[(size_t)i * CutSim::W + w] = v ^ (w == 0 ? (flip & ~1ULL) : flip);
        }
      }
      sim->Run(words, bad, dummy);
      absorbBad();
    }
    return true;
  };
  // 1) Cheap SAT on every pending pair.
  for (unsigned u = 0; u < (1u << n); u++)
    for (unsigned c = 0; c < (1u << m); c++)
      if (!((known[u] >> c) & 1)) decide(u, c, 1000);
  if (!pending()) return;

  const std::vector<int>& tfo = rg.tfo;
  std::vector<char> inTfo;  // dense copy, only for the (rare) prover fallback
  auto denseTfo = [&]() {
    if (inTfo.empty()) {
      inTfo.assign(Abc_NtkObjNumMax(pNtk), 0);
      for (int id : rg.tfo) inTfo[id] = 1;
    }
  };
  if (fFilter) {
    // 2) Window ODC proofs (sound for "allowed") with window sizes in [from, to].
    auto windows = [&](size_t from, size_t to) {
      if (getenv("KL_NO_WINDOW")) return;
      for (unsigned u = 0; u < (1u << n); u++)
        for (unsigned c = 0; c < (1u << m); c++) {
          if ((known[u] >> c) & 1) continue;
          abctime clkW = Abc_Clock();
          for (size_t lim = from; lim <= to; lim *= 4) {
            g_fs.winCalls++;
            if (WindowAllowed(pNtk, cut, tfo, lim, c0[u], c, 2000)) {
              known[u] |= 1u << c;
              g_fs.winProved++;
              break;
            }
            if (lim >= tfo.size()) break;
          }
          g_fs.winTime += 1.0 * (Abc_Clock() - clkW) / CLOCKS_PER_SEC;
        }
    };
    windows(32, 2048);
    // 3) Guided simulation: fix the support of U to SAT models of U = u and
    // randomize every other PI (finds rare witnesses of c not in A(u)).
    std::vector<char> guide(1u << n, 0);
    bool anyGuide = false;
    for (unsigned u = 0; u < (1u << n); u++)
      if (reach[u] == 1 && (known[u] & full) != full) { guide[u] = 1; anyGuide = true; }
    if (anyGuide && !getenv("KL_NO_GUIDE")) {
      g_fs.guided++;
      std::vector<std::vector<std::vector<signed char>>> models(1u << n);
      std::vector<char> tmpReach = reach;
      ReachBySat(pNtk, cut.U, tmpReach, pnSat, &guide, 16, &models);
      std::vector<uint64_t> words((size_t)sim->NumPis() * CutSim::W);
      for (unsigned u = 0; u < (1u << n); u++)
        for (auto& mdl : models[u]) {
          for (int i = 0; i < sim->NumPis(); i++)
            for (int w = 0; w < CutSim::W; w++)
              words[(size_t)i * CutSim::W + w] = mdl[i] < 0 ? XorShift(seed) : (mdl[i] ? ~0ULL : 0ULL);
          sim->Run(words, bad, dummy);
        }
      absorbBad();
    }
    // 4) Correlated windows: side inputs expanded towards U (constants u).
    if (!getenv("KL_NO_CORR")) {
      const std::pair<size_t, int> sched[] = {{128, 8}, {512, 24}, {4096, 64}};
      for (unsigned u = 0; u < (1u << n); u++)
        for (unsigned c = 0; c < (1u << m); c++) {
          if ((known[u] >> c) & 1) continue;
          abctime clkW = Abc_Clock();
          for (auto& sd : sched) {
            g_fs.winCalls++;
            if (WindowAllowed(pNtk, cut, tfo, sd.first, c0[u], c, 2000, u, sd.second)) {
              known[u] |= 1u << c;
              g_fs.winProved++;
              g_fs.corrProved++;
              break;
            }
            if (sd.first >= tfo.size()) break;
          }
          g_fs.winTime += 1.0 * (Abc_Clock() - clkW) / CLOCKS_PER_SEC;
        }
    }
    if (!pending()) return;
  }
  // 5) Full SAT with a larger budget, then the prover / unbounded fallback.
  for (unsigned u = 0; u < (1u << n); u++)
    for (unsigned c = 0; c < (1u << m); c++) {
      if ((known[u] >> c) & 1) continue;
      if (decide(u, c, nConfFinal)) continue;
      g_fs.proveCalls++;
      ms.Query(u, c, 1, lits);  // refresh assumption literals for the fallback
      denseTfo();
      bool allowed = ProveQuery(pNtk, cut, inTfo, u, c, ms.pSat, lits);
      known[u] |= 1u << c;
      if (!allowed) { bad[u] |= 1u << c; masks[u] &= ~(1u << c); }
    }
}

// Base of a KL cut: B = Out(S) u Top(S) with S = V u I(U,V). Extra roots V \ B
// only feed S, so every path from them to a PO crosses a forced node of B:
// A_V(u) = { c : c restricted to B is in A_B(u) }.
IntVec CutBase(Abc_Ntk_t* pNtk, const KLCut& cut) {
  std::vector<int> S;
  std::set<int> inS, isU(cut.U.begin(), cut.U.end());
  std::vector<int> st(cut.V.begin(), cut.V.end());
  while (!st.empty()) {
    int w = st.back();
    st.pop_back();
    if (isU.count(w) || inS.count(w)) continue;
    Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
    if (!Abc_ObjIsNode(p)) continue;
    inS.insert(w);
    S.push_back(w);
    st.push_back(Abc_ObjFaninId0(p));
    st.push_back(Abc_ObjFaninId1(p));
  }
  IntVec base;
  for (int w : S) {
    Abc_Obj_t* p = Abc_NtkObj(pNtk, w);
    Abc_Obj_t* pFo;
    int j, inside = 0;
    bool out = false;
    Abc_ObjForEachFanout(p, pFo, j) {
      if (Abc_ObjIsCo(pFo) || !inS.count(Abc_ObjId(pFo))) out = true;
      else inside++;
    }
    if (out || inside == 0) base.push_back(w);
  }
  std::sort(base.begin(), base.end());
  return base;
}

// Exhaustive simulation (debug only, small |X|).
void FlexBySim(Abc_Ntk_t* pNtk, const KLCut& cut, std::vector<unsigned>& masks) {
  int n = (int)cut.U.size(), m = (int)cut.V.size();
  int nPis = Abc_NtkPiNum(pNtk);
  std::vector<unsigned> bad(1u << n, 0);
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 0);
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<uint64_t> val(nObjs), ref(nObjs);
  uint64_t nPat = 1ULL << nPis;
  uint64_t nBatch = (nPat + 63) / 64;
  Abc_Obj_t* pObj;
  int i;
  auto simulate = [&](std::vector<uint64_t>& s, int forced, unsigned c) {
    int idx;
    Abc_Obj_t* p;
    Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, p, idx) {
      if (!Abc_ObjIsNode(p)) continue;
      int id = Abc_ObjId(p);
      uint64_t a = s[Abc_ObjFaninId0(p)], b = s[Abc_ObjFaninId1(p)];
      if (Abc_ObjFaninC0(p)) a = ~a;
      if (Abc_ObjFaninC1(p)) b = ~b;
      s[id] = a & b;
      if (forced) {
        auto it = std::lower_bound(cut.V.begin(), cut.V.end(), id);
        if (it != cut.V.end() && *it == id) {
          int j = (int)(it - cut.V.begin());
          s[id] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
        }
      }
    }
  };
  for (uint64_t bt = 0; bt < nBatch; bt++) {
    std::fill(ref.begin(), ref.end(), 0);
    ref[Abc_ObjId(Abc_AigConst1(pNtk))] = ~0ULL;
    Abc_NtkForEachPi(pNtk, pObj, i) {
      uint64_t w = 0;
      for (int b = 0; b < 64; b++) {
        uint64_t x = bt * 64 + b;
        if ((x >> i) & 1) w |= 1ULL << b;
      }
      ref[Abc_ObjId(pObj)] = w;
    }
    uint64_t valid = (nPat - bt * 64 >= 64) ? ~0ULL : ((1ULL << (nPat - bt * 64)) - 1);
    simulate(ref, 0, 0);
    for (unsigned c = 0; c < (1u << m); c++) {
      val = ref;
      simulate(val, 1, c);
      uint64_t diff = 0;
      Abc_NtkForEachPo(pNtk, pObj, i) {
        int f = Abc_ObjFaninId0(pObj);
        diff |= ref[f] ^ val[f];
      }
      diff &= valid;
      for (int b = 0; b < 64; b++) {
        if (!((diff >> b) & 1)) continue;
        unsigned u = 0;
        for (int j = 0; j < n; j++) u = (u << 1) | (unsigned)((ref[cut.U[j]] >> b) & 1);
        bad[u] |= 1u << c;
      }
    }
  }
  Vec_PtrFree(vNodes);
  unsigned full = (1u << (1 << m)) - 1;
  masks.assign(1u << n, 0);
  for (unsigned u = 0; u < (1u << n); u++) masks[u] = full & ~bad[u];
}

void PrintCut(const KLCut& cut, const std::vector<unsigned>& masks, bool fSize) {
  for (size_t j = 0; j < cut.V.size(); j++) printf(j ? " %d" : "%d", cut.V[j]);
  printf(":");
  for (int u : cut.U) printf(" %d", u);
  printf(":");
  for (unsigned mk : masks) printf(" %X", mk);
  if (fSize) printf("  [size %d]", cut.size);
  printf("\n");
}

// ---------------------------------------------------------------------------
// S-based formulation.
// Let S = V u I(U,V). (U,V) is a KL cut iff
//   U = B(S) (non-constant fanins of S outside S), |U| <= k, (K3b) holds for U,
//   Out(S) u Top(S) <= V <= S and |V| <= l,
// where Out(S) are nodes of S with a fanout outside S (or a PO) and Top(S) are
// nodes of S without a fanout inside S. The size of the cut is |S|.
// ---------------------------------------------------------------------------

struct Shape {
  IntVec S;     // sorted
  IntVec U;     // sorted, = B(S)
  IntVec base;  // sorted, = Out(S) u Top(S)
};

struct VecHash {
  size_t operator()(const IntVec& v) const {
    uint64_t h = 1469598103934665603ULL;
    for (int x : v) {
      h ^= (uint64_t)(uint32_t)x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
      h *= 1099511628211ULL;
    }
    return (size_t)h;
  }
};

// 128-bit fingerprint of an int sequence (two independent 64-bit hashes).
struct Fp {
  uint64_t a, b;
  bool operator==(const Fp& o) const { return a == o.a && b == o.b; }
};
struct FpHash {
  size_t operator()(const Fp& f) const { return (size_t)(f.a ^ (f.b * 0x9E3779B97F4A7C15ULL)); }
};
inline uint64_t Mix64(uint64_t x) {
  x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33;
  return x;
}
inline void FpAdd(Fp& f, int v) {
  uint64_t x = (uint64_t)(uint32_t)v;
  f.a = Mix64(f.a ^ (x + 0x632BE59BD9B4E019ULL));
  f.b = Mix64(f.b + x * 0x85EBCA77C2B2AE63ULL + 0x27D4EB2F165667C5ULL);
}
Fp FpOf(const IntVec& v, Fp f = Fp{0x243F6A8885A308D3ULL, 0x13198A2E03707344ULL}) {
  for (int x : v) FpAdd(f, x);
  return f;
}

bool Disjoint(const IntVec& a, const IntVec& b) {
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) return false;
    if (a[i] < b[j]) i++; else j++;
  }
  return true;
}

IntVec SetUnion(const IntVec& a, const IntVec& b) {
  IntVec r;
  r.reserve(a.size() + b.size());
  std::set_union(a.begin(), a.end(), b.begin(), b.end(), std::back_inserter(r));
  return r;
}

class Engine {
 public:
  Engine(Abc_Ntk_t* pNtk, int k, int l, bool fAll, bool fMffw, bool fBound)
      : pNtk_(pNtk), k_(k), l_(l), fAll_(fAll), fMffw_(fMffw), fBound_(fBound) {
    n_ = Abc_NtkObjNumMax(pNtk);
    kind_.assign(n_, 0);
    f0_.assign(n_, -1);
    f1_.assign(n_, -1);
    fo_.assign(n_, 0);
    po_.assign(n_, 0);
    mS_.assign(n_, 0);
    mU_.assign(n_, 0);
    mX_.assign(n_, 0);
    cnt_.assign(n_, 0);
    cov_.assign(n_, 0);
    wMark_.assign(n_, 0);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachObj(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      if (Abc_ObjIsCi(pObj)) kind_[id] = 1;
      else if (Abc_ObjIsNode(pObj)) {
        kind_[id] = 2;
        f0_[id] = Abc_ObjFaninId0(pObj);
        f1_[id] = Abc_ObjFaninId1(pObj);
      } else if (pObj == Abc_AigConst1(pNtk)) kind_[id] = 3;
      fo_[id] = Abc_ObjFanoutNum(pObj);
    }
    Abc_NtkForEachPo(pNtk, pObj, i) po_[Abc_ObjFaninId0(pObj)] = 1;
    EnumerateCuts(pNtk, k, cuts_);
    Abc_AigForEachAnd(pNtk, pObj, i) ands_.push_back(Abc_ObjId(pObj));
    std::sort(ands_.begin(), ands_.end());
    if (fMffw_) BuildCutHash();
  }

  long long stStates = 0, stPieces = 0, stCombos = 0, stCand = 0, stCandU = 0, stKids = 0, stC1 = 0, stC2 = 0, stC3 = 0, stC3idx = 0;

  // Fills `out` with the shapes of the maximum KL cuts (or all, with fAll).
  void RunTops(std::vector<Shape>& out);    // method A
  void RunPieces(std::vector<Shape>& out);  // method B

 private:
  // ---- (D) evaluation of a node set by fanout counting: O(|S|), no fanout scan.
  bool Eval(const IntVec& S, IntVec& U, IntVec& base) {
    ++ep_;
    for (int s : S) mS_[s] = ep_;
    U.clear();
    base.clear();
    for (int s : S) {
      int fs[2] = {f0_[s], f1_[s]};
      for (int f : fs) {
        if (mS_[f] == ep_) { cnt_[f]++; continue; }
        if (kind_[f] == 3) continue;
        if (mU_[f] != ep_) { mU_[f] = ep_; U.push_back(f); }
      }
    }
    for (int s : S)
      if (cnt_[s] == 0 || cnt_[s] < fo_[s]) base.push_back(s);
    for (int s : S) cnt_[s] = 0;
    if ((int)U.size() > k_ || (int)base.size() > l_) return false;
    std::sort(U.begin(), U.end());
    return K3b(U);
  }

  // (K3b): every leaf has a path to a PI avoiding the other leaves.
  bool K3b(const IntVec& U) {
    for (int u : U) {
      if (kind_[u] == 1) continue;
      ++epU_;
      bool found = false;
      stack_.clear();
      stack_.push_back(f0_[u]);
      stack_.push_back(f1_[u]);
      while (!stack_.empty()) {
        int w = stack_.back();
        stack_.pop_back();
        if (mX_[w] == epU_) continue;
        mX_[w] = epU_;
        if (std::binary_search(U.begin(), U.end(), w)) continue;  // blocked by another leaf
        if (kind_[w] == 1) { found = true; break; }
        if (kind_[w] != 2) continue;
        stack_.push_back(f0_[w]);
        stack_.push_back(f1_[w]);
      }
      if (!found) return false;
    }
    return true;
  }

  // Nodes reachable from `tops` without passing `leaves` (sorted). False if a PI is hit.
  bool Traverse(const IntVec& tops, const IntVec& leaves, IntVec& S) {
    ++ep_;
    for (int u : leaves) mU_[u] = ep_;
    S.clear();
    stack_.clear();
    for (int t : tops) {
      if (mS_[t] == ep_) continue;
      mS_[t] = ep_;
      stack_.push_back(t);
    }
    while (!stack_.empty()) {
      int w = stack_.back();
      stack_.pop_back();
      if (mU_[w] == ep_) continue;
      if (kind_[w] == 1) return false;
      if (kind_[w] != 2) continue;
      S.push_back(w);
      int fs[2] = {f0_[w], f1_[w]};
      for (int f : fs)
        if (mS_[f] != ep_) { mS_[f] = ep_; stack_.push_back(f); }
    }
    std::sort(S.begin(), S.end());
    return true;
  }

  void Record(const Shape& sh, std::vector<Shape>& out) {
    int size = (int)sh.S.size();
    if (!fAll_) {
      if (size < best_) return;
      if (size > best_) { best_ = size; out.clear(); }
    }
    out.push_back(sh);
  }

  // ---- (C) MFFW-style hash: cut leaf set -> atoms whose cut is exactly that set.
  void BuildCutHash() {
    for (int t : ands_)
      for (size_t c = 1; c < cuts_[t].size(); c++) cutHash_[cuts_[t][c]].push_back({t, (int)c});
  }
  // |D(U)| upper bound on |S| for any S with B(S) <= U (DATE'25 Lemma 2/3).
  int MffwSize(const IntVec& U) {
    int n = (int)U.size(), total = 0;
    ++epD_;
    IntVec sub;
    for (unsigned msk = 1; msk < (1u << n); msk++) {
      sub.clear();
      for (int j = 0; j < n; j++) if ((msk >> j) & 1) sub.push_back(U[j]);
      auto it = cutHash_.find(sub);
      if (it == cutHash_.end()) continue;
      for (auto& tc : it->second)
        if (dMark_[tc.first] != epD_) { dMark_[tc.first] = epD_; total++; }
    }
    return total;
  }
  void MffwAtoms(const IntVec& U, std::vector<std::pair<int, int>>& res) {
    int n = (int)U.size();
    res.clear();
    IntVec sub;
    for (unsigned msk = 1; msk < (1u << n); msk++) {
      sub.clear();
      for (int j = 0; j < n; j++) if ((msk >> j) & 1) sub.push_back(U[j]);
      auto it = cutHash_.find(sub);
      if (it != cutHash_.end()) res.insert(res.end(), it->second.begin(), it->second.end());
    }
  }

  // ---- method A
  void TopsRec(size_t start, IntVec& tops, const IntVec& leaves, std::vector<Shape>& out);
  // ---- method B
  struct Atom {
    int top;
    int cut;
    IntVec cone;
    uint64_t sig;  // leaf signature of the cut
  };
  void GrowPiece(const IntVec& S, const IntVec& U, const IntVec& tops);
  void GrowBranch(const IntVec& S, const IntVec& U, const IntVec& tops, const IntVec& frozen,
                  const IntVec& excl);
  std::unordered_set<Fp, FpHash> pieceSeen_, stateSeen_;
  int maxPiece_ = 0;
  std::unordered_map<IntVec, std::vector<int>, VecHash> cutIdx0_, cutIdx1_;
  void Combine(size_t start, const Shape& cur, int nPieces, std::vector<Shape>& out);

  Abc_Ntk_t* pNtk_;
  int k_, l_, n_;
  bool fAll_, fMffw_, fBound_;
  int epC_ = 0, epW_ = 0;
  IntVec cov_, kidAtoms_, wMark_;
  std::vector<std::pair<int, int>> escOwner_;
  IntVec poNodes_, atomMark_;
  int epA_ = 0;
  int best_ = 0;
  int ep_ = 0, epU_ = 0, epD_ = 0;
  IntVec kind_, f0_, f1_, fo_, po_, mS_, mU_, mX_, cnt_, stack_;
  IntVec dMark_ = IntVec();
  std::vector<std::vector<IntVec>> cuts_;
  IntVec ands_;
  std::unordered_map<IntVec, std::vector<std::pair<int, int>>, VecHash> cutHash_;
  std::unordered_set<IntVec, VecHash> seen_;
  std::vector<Atom> atoms_;
  std::vector<IntVec> nodeAtoms_;
  std::unordered_map<long long, int> atomId_;  // (top, cut) -> atom
  std::vector<Shape> pieces_;
  std::vector<std::vector<int>> bySize_;
  std::unordered_map<int, std::vector<int>> byLeaf_;
  std::vector<uint64_t> pieceSig_;
};

// Method A: choose only the tops of S (|Top| <= l), one cut each; every other
// root is forced (Out(S)) or a free extra root added at expansion time.
void Engine::RunTops(std::vector<Shape>& out) {
  if (fMffw_) dMark_.assign(n_, 0);
  IntVec tops, leaves;
  TopsRec(0, tops, leaves, out);
}

void Engine::TopsRec(size_t start, IntVec& tops, const IntVec& leaves, std::vector<Shape>& out) {
  if ((int)tops.size() == l_) return;
  IntVec merged, S, U, base;
  for (size_t r = start; r < ands_.size(); r++) {
    int t = ands_[r];
    if (std::binary_search(leaves.begin(), leaves.end(), t)) continue;
    const std::vector<IntVec>& ct = cuts_[t];
    for (size_t c = 1; c < ct.size(); c++) {
      if (!MergeCut(leaves, ct[c], k_, merged)) continue;
      bool clash = false;
      for (int x : tops) if (std::binary_search(merged.begin(), merged.end(), x)) { clash = true; break; }
      if (clash) continue;
      // (C) once the leaf budget is used up, the final S lies inside D(merged).
      if (fMffw_ && !fAll_ && (int)merged.size() == k_ && MffwSize(merged) < best_) continue;
      tops.push_back(t);
      if (Traverse(tops, merged, S) && !S.empty()) {
        stStates++;
        if (seen_.insert(S).second && Eval(S, U, base)) Record({S, U, base}, out);
      }
      IntVec keep = merged;
      TopsRec(r + 1, tops, keep, out);
      tops.pop_back();
    }
  }
}

// Method B: (1) grow connected pieces from atoms cone(t, C), adding only atoms that
// overlap the current piece; (2) combine node-disjoint pieces by branch and bound.
void Engine::RunPieces(std::vector<Shape>& out) {
  if (fMffw_) dMark_.assign(n_, 0);
  nodeAtoms_.assign(n_, {});
  IntVec one(1), S;
  for (int t : ands_) {
    for (size_t c = 1; c < cuts_[t].size(); c++) {
      one[0] = t;
      if (!Traverse(one, cuts_[t][c], S)) continue;
      int a = (int)atoms_.size();
      atomId_[((long long)t << 32) | (long long)c] = a;
      for (int s : S) nodeAtoms_[s].push_back(a);
      atoms_.push_back({t, (int)c, S, CutSign(cuts_[t][c])});
    }
  }
  atomMark_.assign(atoms_.size(), 0);
  for (size_t a = 0; a < atoms_.size(); a++) {
    const IntVec& C = cuts_[atoms_[a].top][atoms_[a].cut];
    cutIdx0_[C].push_back((int)a);
    for (size_t y = 0; y < C.size(); y++) {
      IntVec d = C;
      d.erase(d.begin() + y);
      cutIdx1_[d].push_back((int)a);
    }
  }
  for (size_t a = 0; a < atoms_.size(); a++) {
    IntVec tops(1, atoms_[a].top);
    if (getenv("KL_NO_BRANCH")) GrowPiece(atoms_[a].cone, cuts_[atoms_[a].top][atoms_[a].cut], tops);
    else GrowBranch(atoms_[a].cone, cuts_[atoms_[a].top][atoms_[a].cut], tops, IntVec(), IntVec());
  }
  // Growth structures are no longer needed: release their memory before combining.
  std::unordered_set<IntVec, VecHash>().swap(seen_);
  std::unordered_set<Fp, FpHash>().swap(pieceSeen_);
  std::unordered_set<Fp, FpHash>().swap(stateSeen_);
  std::vector<IntVec>().swap(nodeAtoms_);
  decltype(cutIdx0_)().swap(cutIdx0_);
  decltype(cutIdx1_)().swap(cutIdx1_);
  if (!fAll_) {  // drop late full-output pieces that are below the final maximum
    size_t w = 0;
    for (size_t r = 0; r < pieces_.size(); r++)
      if ((int)pieces_[r].base.size() < l_ || (int)pieces_[r].S.size() >= maxPiece_) {
        if (w != r) pieces_[w] = std::move(pieces_[r]);  // no self-move
        w++;
      }
    pieces_.resize(w);
    pieces_.shrink_to_fit();
  }
  std::sort(pieces_.begin(), pieces_.end(),
            [](const Shape& a, const Shape& b) { return a.S.size() > b.S.size(); });
  bySize_.assign(k_ + 1, {});
  pieceSig_.resize(pieces_.size());
  for (size_t j = 0; j < pieces_.size(); j++) {
    bySize_[std::min((int)pieces_[j].U.size(), k_)].push_back((int)j);
    for (int x : pieces_[j].U) byLeaf_[x].push_back((int)j);
    pieceSig_[j] = CutSign(pieces_[j].U);
  }
  Shape empty;
  Combine(0, empty, 0, out);
}

void Engine::GrowPiece(const IntVec& S, const IntVec& U, const IntVec& tops) {
  if (!seen_.insert(S).second) return;
  stStates++;
  IntVec Ub, base;
  if (Eval(S, Ub, base)) { pieces_.push_back({S, Ub, base}); stPieces++; }
  if ((int)tops.size() == l_) return;
  // Escaping edges w -> f of non-top nodes. Edges into a PO can never be absorbed.
  ++ep_;
  for (int s : S) mS_[s] = ep_;
  escOwner_.clear();
  poNodes_.clear();
  for (int w : S) {
    if (std::binary_search(tops.begin(), tops.end(), w)) continue;
    Abc_Obj_t* pW = Abc_NtkObj(pNtk_, w);
    Abc_Obj_t* pFo;
    int j;
    bool drivesPo = false;
    Abc_ObjForEachFanout(pW, pFo, j) {
      int f = Abc_ObjId(pFo);
      if (mS_[f] == ep_) continue;
      if (Abc_ObjIsCo(pFo)) drivesPo = true;
      else escOwner_.push_back({f, w});  // every edge stays a candidate source
    }
    if (drivesPo) poNodes_.push_back(w);
  }
  int permPo = (int)poNodes_.size();
  if ((int)tops.size() + 1 + permPo > l_) return;
  if (escOwner_.empty()) return;  // closed piece: any overlapping atom would nest a top
  std::sort(escOwner_.begin(), escOwner_.end());
  // Candidates: an atom extending S must contain an escaping target f
  // (it contains a node of S but not its own top, so it crosses an escaping edge).
  std::vector<int> cand;
  if (fMffw_ && (int)U.size() == k_) {
    std::vector<std::pair<int, int>> tc;
    MffwAtoms(U, tc);  // (C): leaf budget exhausted, cut must lie inside U
    for (auto& p : tc) cand.push_back(atomId_[((long long)p.first << 32) | (long long)p.second]);
  } else {
    // One slot left (it goes to the new top): the new atom must absorb every
    // escaping edge of every node that is not already a root because of a PO,
    // so it lies in the intersection of nodeAtoms_[f] over those targets.
    IntVec must;
    if (fBound_ && l_ - (int)tops.size() - permPo == 1) {
      for (auto& p : escOwner_)
        if (!std::binary_search(poNodes_.begin(), poNodes_.end(), p.second)) must.push_back(p.first);
      std::sort(must.begin(), must.end());
      must.erase(std::unique(must.begin(), must.end()), must.end());
    }
    if (!must.empty()) {
      int best = must[0];
      for (int f : must) if (nodeAtoms_[f].size() < nodeAtoms_[best].size()) best = f;
      for (int a : nodeAtoms_[best]) {
        const IntVec& cone = atoms_[a].cone;
        bool all = true;
        for (int f : must)
          if (!std::binary_search(cone.begin(), cone.end(), f)) { all = false; break; }
        if (all) cand.push_back(a);
      }
    } else {
      int prev = -1;
      for (auto& p : escOwner_) {
        if (p.first == prev) continue;
        prev = p.first;
        cand.insert(cand.end(), nodeAtoms_[p.first].begin(), nodeAtoms_[p.first].end());
      }
    }
  }
  IntVec merged;
  std::vector<IntVec> kidLeaves;
  kidAtoms_.clear();
  uint64_t sigU = CutSign(U);
  ++epA_;
  for (int a : cand) {
    stCand++;
    if (atomMark_[a] == epA_) continue;  // duplicate candidate
    atomMark_[a] = epA_;
    stCandU++;
    const Atom& at = atoms_[a];
    if (__builtin_popcountll(sigU | at.sig) > k_) continue;
    int t = at.top;
    if (mS_[t] == ep_) continue;
    if (std::binary_search(U.begin(), U.end(), t)) continue;
    const IntVec& C = cuts_[t][at.cut];
    if (!MergeCut(U, C, k_, merged)) continue;
    if (!Disjoint(C, S)) continue;          // new leaves may not cut the piece
    if (!Disjoint(at.cone, U)) continue;    // old leaves may not cut the atom
    if (Disjoint(at.cone, S)) continue;     // must overlap (connected piece)
    bool nested = false;
    for (int x : tops) if (std::binary_search(at.cone.begin(), at.cone.end(), x)) { nested = true; break; }
    if (nested) continue;                   // tops of a piece are never nested
    kidAtoms_.push_back(a);
    kidLeaves.push_back(merged);
    stKids++;
  }
  if (kidAtoms_.empty()) return;
  // Output lower bound. An escaping edge w->f can only ever be absorbed by an atom
  // compatible now (a later atom containing f also contains w, so it is a candidate
  // today and every compatibility test only gets stricter). Nodes with an
  // unabsorbable edge stay roots; every growth step adds one more top.
  if (fBound_) {
    ++epC_;
    for (int a : kidAtoms_)
      for (int x : atoms_[a].cone) cov_[x] = epC_;
    int perm = permPo;
    ++epW_;
    for (int w : poNodes_) wMark_[w] = epW_;
    for (auto& p : escOwner_)
      if (cov_[p.first] != epC_ && wMark_[p.second] != epW_) { wMark_[p.second] = epW_; perm++; }
    int dead = epW_;  // nodes marked in this epoch are permanent
    int r = l_ - (int)tops.size() - perm;
    if (r < 1) return;
    int nE = 0;
    {
      int prev = -1;
      IntVec ws;
      for (auto& p : escOwner_) if (wMark_[p.second] != dead) ws.push_back(p.second);
      std::sort(ws.begin(), ws.end());
      for (int w : ws) if (w != prev) { nE++; prev = w; }
    }
    if (nE > 0) {
      int maxCover = 0;
      for (int a : kidAtoms_) {
        ++epW_;
        int c = 0;
        for (int x : atoms_[a].cone) {
          if (mS_[x] == ep_) continue;
          auto lo = std::lower_bound(escOwner_.begin(), escOwner_.end(), std::make_pair(x, INT_MIN));
          for (; lo != escOwner_.end() && lo->first == x; ++lo)
            if (wMark_[lo->second] != dead && wMark_[lo->second] != epW_) { wMark_[lo->second] = epW_; c++; }
        }
        maxCover = std::max(maxCover, c);
      }
      bool feasible = false;
      for (int a = 1; a <= r && !feasible; a++)
        feasible = a + std::max(0, nE - a * maxCover) <= r;
      if (!feasible) return;
    }
  }
  std::vector<int> atomsHere = kidAtoms_;
  for (size_t i = 0; i < atomsHere.size(); i++) {
    const Atom& at = atoms_[atomsHere[i]];
    IntVec nt = tops;
    nt.push_back(at.top);
    std::sort(nt.begin(), nt.end());
    GrowPiece(SetUnion(S, at.cone), kidLeaves[i], nt);
  }
}

// Growth by branching on one escaping edge w -> f: in the final piece either f is
// absorbed (some atom containing f is added now; it also contains w) or w stays a
// root ("frozen", one output slot). Atoms crossing edges of frozen or PO-driving
// nodes may still be added once no unresolved edge is left, so the search stays
// complete; states are (S, frozen).
void Engine::GrowBranch(const IntVec& S, const IntVec& U, const IntVec& tops, const IntVec& frozen,
                        const IntVec& excl) {
  Fp fpS = FpOf(S);
  Fp key = fpS;
  FpAdd(key, -1);
  for (int x : frozen) FpAdd(key, x);
  FpAdd(key, -2);
  for (int x : excl) FpAdd(key, x);
  if (!stateSeen_.insert(key).second) return;
  stStates++;
  if (pieceSeen_.insert(fpS).second) {
    IntVec Ub, base;
    if (Eval(S, Ub, base)) {
      stPieces++;
      // A piece using all l outputs combines with nothing; if it is smaller than a
      // piece already found it can never be maximum (unless all cuts are wanted).
      bool keep = fAll_ || (int)base.size() < l_ || (int)S.size() >= maxPiece_;
      maxPiece_ = std::max(maxPiece_, (int)S.size());
      if (keep) pieces_.push_back({S, Ub, base});
    }
  }
  if ((int)tops.size() == l_) return;
  ++ep_;
  for (int s : S) mS_[s] = ep_;
  std::vector<std::pair<int, int>> esc;  // (target f, owner w), non-top owners
  IntVec poN;
  for (int w : S) {
    if (std::binary_search(tops.begin(), tops.end(), w)) continue;
    Abc_Obj_t* pW = Abc_NtkObj(pNtk_, w);
    Abc_Obj_t* pFo;
    int j;
    bool drivesPo = false;
    Abc_ObjForEachFanout(pW, pFo, j) {
      int f = Abc_ObjId(pFo);
      if (mS_[f] == ep_) continue;
      if (Abc_ObjIsCo(pFo)) drivesPo = true;
      else esc.push_back({f, w});
    }
    if (drivesPo) poN.push_back(w);
  }
  if (esc.empty()) return;
  IntVec fixedOut = SetUnion(poN, frozen);
  int r0 = l_ - (int)tops.size() - (int)fixedOut.size();  // slots for new tops / freezes
  if (r0 < 1) return;
  std::vector<std::pair<int, int>> targets;
  for (auto& e : esc)
    if (!std::binary_search(fixedOut.begin(), fixedOut.end(), e.second)) targets.push_back(e);
  std::vector<int> cand;
  int wStar = -1;
  // Candidates by leaf budget: with b = k - |U| <= 1 a new cut lies in U plus at
  // most one new leaf, which the cut index (MFFW-style hash) enumerates directly.
  int budget = k_ - (int)U.size();
  auto budgetCands = [&](std::vector<int>& out) {
    int nu = (int)U.size();
    IntVec sub;
    for (unsigned msk = 0; msk < (1u << nu); msk++) {
      sub.clear();
      for (int j = 0; j < nu; j++) if ((msk >> j) & 1) sub.push_back(U[j]);
      auto it0 = cutIdx0_.find(sub);
      if (it0 != cutIdx0_.end()) out.insert(out.end(), it0->second.begin(), it0->second.end());
      if (budget == 1) {
        auto it1 = cutIdx1_.find(sub);
        if (it1 != cutIdx1_.end()) out.insert(out.end(), it1->second.begin(), it1->second.end());
      }
    }
    stC3idx += out.size();
  };
  bool useIdx = budget <= 1 && !getenv("KL_NO_CUTIDX");
  auto containsAll = [&](int a, const IntVec& fs) {
    const IntVec& cone = atoms_[a].cone;
    for (int f : fs)
      if (!std::binary_search(cone.begin(), cone.end(), f)) return false;
    return true;
  };
  if (!targets.empty() && r0 == 1) {
    // Last slot goes to the new top: it must absorb every unresolved edge.
    IntVec must;
    for (auto& e : targets) must.push_back(e.first);
    std::sort(must.begin(), must.end());
    must.erase(std::unique(must.begin(), must.end()), must.end());
    int bestF = must[0];
    for (int f : must) if (nodeAtoms_[f].size() < nodeAtoms_[bestF].size()) bestF = f;
    std::vector<int> src;
    if (useIdx && nodeAtoms_[bestF].size() > 64) budgetCands(src);
    else src = nodeAtoms_[bestF];
    for (int a : src) if (containsAll(a, must)) cand.push_back(a);
  } else if (!targets.empty()) {
    auto bestE = targets[0];
    for (auto& e : targets)
      if (nodeAtoms_[e.first].size() < nodeAtoms_[bestE.first].size()) bestE = e;
    wStar = bestE.second;
    if (useIdx && nodeAtoms_[bestE.first].size() > 64) {
      std::vector<int> src;
      budgetCands(src);
      IntVec one(1, bestE.first);
      for (int a : src) if (containsAll(a, one)) cand.push_back(a);
    } else {
      cand = nodeAtoms_[bestE.first];
    }
  } else {
    // Only optional edges (owners already roots) are left: any atom crossing one.
    size_t total = 0;
    for (auto& e : esc) total += nodeAtoms_[e.first].size();
    if (useIdx && total > 64) budgetCands(cand);
    else for (auto& e : esc) cand.insert(cand.end(), nodeAtoms_[e.first].begin(), nodeAtoms_[e.first].end());
  }
  if (!targets.empty() && r0 == 1) stC1 += cand.size(); else if (!targets.empty()) stC2 += cand.size(); else stC3 += cand.size();
  IntVec merged;
  std::vector<std::pair<int, IntVec>> kids;
  uint64_t sigU = CutSign(U);
  ++epA_;
  for (int a : cand) {
    stCand++;
    if (atomMark_[a] == epA_) continue;
    atomMark_[a] = epA_;
    stCandU++;
    const Atom& at = atoms_[a];
    if (__builtin_popcountll(sigU | at.sig) > k_) continue;
    int t = at.top;
    if (mS_[t] == ep_) continue;
    if (std::binary_search(U.begin(), U.end(), t)) continue;
    const IntVec& C = cuts_[t][at.cut];
    if (!MergeCut(U, C, k_, merged)) continue;
    if (!Disjoint(C, S)) continue;
    if (!Disjoint(at.cone, U)) continue;
    if (Disjoint(at.cone, S)) continue;
    bool nested = false;
    for (int x : tops) if (std::binary_search(at.cone.begin(), at.cone.end(), x)) { nested = true; break; }
    if (nested) continue;
    kids.push_back({a, merged});
    stKids++;
  }
  for (auto& kd : kids) {
    const Atom& at = atoms_[kd.first];
    IntVec nt = tops;
    nt.push_back(at.top);
    std::sort(nt.begin(), nt.end());
    GrowBranch(SetUnion(S, at.cone), kd.second, nt, frozen, excl);
  }
  if (wStar >= 0) {  // w* stays a root
    IntVec nf = frozen;
    nf.insert(std::lower_bound(nf.begin(), nf.end(), wStar), wStar);
    GrowBranch(S, U, tops, nf, excl);
  }

}

void Engine::Combine(size_t start, const Shape& cur, int nPieces, std::vector<Shape>& out) {
  int used = (int)cur.base.size();
  int curSize = (int)cur.S.size();
  int r = l_ - used;
  // Candidate pieces after index `start`: either |U_p| <= budget (bucket lists) or
  // sharing a leaf with cur (leaf lists). Lists are in index order = size order,
  // so a list is abandoned as soon as the size bound fails.
  std::vector<int> cand;
  auto bound = [&](int j) { return fAll_ || curSize + (int)pieces_[j].S.size() * r >= best_; };
  auto take = [&](const std::vector<int>& lst) {
    auto it = std::upper_bound(lst.begin(), lst.end(), (int)start - 1);
    for (; it != lst.end(); ++it) {
      if (!bound(*it)) break;
      cand.push_back(*it);
    }
  };
  if (nPieces == 0) {
    for (size_t j = start; j < pieces_.size() && bound((int)j); j++) cand.push_back((int)j);
  } else {
    int budget = k_ - (int)cur.U.size();
    for (int b = 1; b <= budget && b < (int)bySize_.size(); b++) take(bySize_[b]);
    for (int x : cur.U) {
      auto itL = byLeaf_.find(x);
      if (itL != byLeaf_.end()) take(itL->second);
    }
    std::sort(cand.begin(), cand.end());
    cand.erase(std::unique(cand.begin(), cand.end()), cand.end());
  }
  IntVec U;
  for (int j : cand) {
    const Shape& p = pieces_[j];
    if (!bound(j)) break;  // cand is sorted by index = size
    if (used + (int)p.base.size() > l_) continue;
    if (__builtin_popcountll(CutSign(cur.U) | pieceSig_[j]) > k_) continue;
    if (!MergeCut(cur.U, p.U, k_, U)) continue;
    if (!Disjoint(p.S, cur.S) || !Disjoint(p.S, cur.U) || !Disjoint(p.U, cur.S)) continue;
    if (nPieces > 0 && !K3b(U)) continue;  // more leaves only block more paths
    stCombos++;
    Shape nx{SetUnion(cur.S, p.S), U, SetUnion(cur.base, p.base)};
    Record(nx, out);
    if (used + (int)p.base.size() < l_) Combine((size_t)j + 1, nx, nPieces + 1, out);
  }
}

// All KL cuts (U, V) for a shape: V = base plus any extra roots from S \ base.
void ExpandShape(const Shape& sh, int l, std::vector<KLCut>& res) {
  IntVec extra;
  for (int s : sh.S)
    if (!std::binary_search(sh.base.begin(), sh.base.end(), s)) extra.push_back(s);
  int room = l - (int)sh.base.size();
  IntVec pick;
  std::function<void(size_t)> rec = [&](size_t st) {
    IntVec V = SetUnion(sh.base, pick);
    res.push_back({V, sh.U, (int)sh.S.size()});
    if ((int)pick.size() == room) return;
    for (size_t i = st; i < extra.size(); i++) {
      IntVec save = pick;
      pick.push_back(extra[i]);
      std::sort(pick.begin(), pick.end());
      rec(i + 1);
      pick = save;
    }
  };
  rec(0);
}

}  // namespace

int Lsv_CommandKLFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l;
  bool fAll = false, fSim = false, fBrute = false, fMffw = false, fVerbose = false, fBound = true, fFilter = true;
  int mode = 2;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "m:asbcnxvh")) != EOF) {
    switch (c) {
      case 'm': mode = atoi(globalUtilOptarg); break;  // 0 baseline, 1 tops (A), 2 pieces (B)
      case 'a': fAll = true; break;    // debug: print every KL cut with its size
      case 's': fSim = true; break;    // debug: flexibility by exhaustive simulation
      case 'b': fBrute = true; break;  // debug: brute-force KL cut enumeration
      case 'c': fMffw = true; break;   // MFFW hash bound / candidates (C)
      case 'v': fVerbose = true; break;
      case 'n': fBound = false; break;  // disable the output lower bound
      case 'x': fFilter = false; break; // disable c0 + simulation filtering before SAT
      default: goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) goto usage;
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
  {
    std::vector<KLCut> cuts;
    if (fBrute) {
      BruteForceKL(pNtk, k, l, cuts);
      if (!fAll) {
        int best = 0;
        for (auto& ct : cuts) best = std::max(best, ct.size);
        std::vector<KLCut> keep;
        for (auto& ct : cuts) if (ct.size == best) keep.push_back(ct);
        cuts.swap(keep);
      }
    } else if (mode == 0) {
      KLEnumerator(pNtk, k, l, fAll).Run(cuts);
    } else {
      abctime clk = Abc_Clock();
      Engine eng(pNtk, k, l, fAll, fMffw, fBound);
      std::vector<Shape> shapes;
      if (mode == 1) eng.RunTops(shapes);
      else eng.RunPieces(shapes);
      std::set<std::pair<IntVec, IntVec>> dedup;
      std::vector<KLCut> all;
      for (const Shape& sh : shapes) ExpandShape(sh, l, all);
      for (KLCut& ct : all)
        if (dedup.insert(std::make_pair(ct.V, ct.U)).second) cuts.push_back(ct);
      if (fVerbose)
        fprintf(stderr, "[kl] c1=%lld c2=%lld c3=%lld (idx %lld) cand=%lld uniq=%lld kids=%lld states=%lld pieces=%lld combos=%lld shapes=%zu cuts=%zu enum=%.2fs\n",
                eng.stC1, eng.stC2, eng.stC3, eng.stC3idx, eng.stCand, eng.stCandU, eng.stKids, eng.stStates, eng.stPieces, eng.stCombos, shapes.size(), cuts.size(),
                1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC);
    }
    std::sort(cuts.begin(), cuts.end(), [](const KLCut& a, const KLCut& b) {
      return a.V != b.V ? a.V < b.V : a.U < b.U;
    });
    std::vector<unsigned> masks;
    abctime clkF = Abc_Clock();
    long long nSat = 0;
    int nDone = 0;
    std::map<std::pair<IntVec, IntVec>, std::vector<unsigned>> baseFlex;  // (B, U) -> A_B
    for (const KLCut& cut : cuts) {
      IntVec B = getenv("KL_NO_BASE") ? cut.V : CutBase(pNtk, cut);
      auto key = std::make_pair(B, cut.U);
      auto it = baseFlex.find(key);
      if (it == baseFlex.end()) {
        KLCut bc{B, cut.U, cut.size};
        std::vector<unsigned> mb;
        if (fSim) FlexBySim(pNtk, bc, mb);
        else FlexBySat(pNtk, bc, mb, fFilter, &nSat);
        it = baseFlex.emplace(key, mb).first;
      }
      // Project every root value c over V onto B.
      int m = (int)cut.V.size(), mb = (int)B.size();
      std::vector<int> pos(mb);
      for (int j = 0; j < mb; j++)
        pos[j] = (int)(std::lower_bound(cut.V.begin(), cut.V.end(), B[j]) - cut.V.begin());
      masks.assign(it->second.size(), 0);
      for (size_t u = 0; u < masks.size(); u++)
        for (unsigned c = 0; c < (1u << m); c++) {
          unsigned cb = 0;
          for (int j = 0; j < mb; j++) cb = (cb << 1) | ((c >> (m - 1 - pos[j])) & 1);
          if ((it->second[u] >> cb) & 1) masks[u] |= 1u << c;
        }
      PrintCut(cut, masks, fAll);
      if (fVerbose && (++nDone % 100 == 0 || getenv("KL_EACH")))
        fprintf(stderr, "[kl] %d cuts %.1fs; window %lld/%lld (corr %lld) %.1fs; guided %lld; full %lld (prove %lld) %.1fs\n", nDone,
                1.0 * (Abc_Clock() - clkF) / CLOCKS_PER_SEC, g_fs.winProved, g_fs.winCalls, g_fs.corrProved, g_fs.winTime,
                g_fs.guided, g_fs.fullCalls, g_fs.proveCalls, g_fs.fullTime);
    }
    if (fVerbose)
      fprintf(stderr, "[kl] flex=%.2fs for %zu cuts, %lld SAT calls; window %lld/%lld proved %.2fs; full %lld (prove %lld) %.2fs\n", 1.0 * (Abc_Clock() - clkF) / CLOCKS_PER_SEC, cuts.size(), nSat, g_fs.winProved, g_fs.winCalls, g_fs.winTime, g_fs.fullCalls, g_fs.proveCalls, g_fs.fullTime);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
