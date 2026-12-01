#include "ext-lsv/lsvKl.h"

#include "ext-lsv/lsvCut.h"

#include <algorithm>
#include <cstdint>
#include <iterator>
#include <map>
#include <utility>

namespace {

// Builds every candidate (U, V) as a union of one non-trivial cut per root,
// then checks it exactly against (K2)-(K4).
//
// Completeness: in a KL cut, the leaves a root v reaches without passing
// another leaf form an irredundant cut of v (the path v -> u avoids the other
// leaves by construction, and u -> PI avoids them by K3). The PA1 merge
// enumeration produces every irredundant cut with at most k leaves, so every
// KL cut is reachable as such a union.
//
// Pruning (maximum mode only): the nodes a traversal from v_i visits avoid
// U, hence avoid v_i's chosen cut C_i, so they lie in cone(v_i, C_i), the AND
// nodes reachable from v_i without entering C_i. Thus
//   size(U, V) = |V| + |interior| <= sum_i |cone(v_i, C_i)|.
// Roots are tried in decreasing order of their largest cone and cuts in
// decreasing cone order, so a branch whose bound drops strictly below the
// best size found so far can be cut off together with all later siblings.
// Strict comparison keeps every cut that ties with the final maximum.
class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* pNtk, int k, int l, int fAll, Lsv_KlStats* pStats)
      : pNtk_(pNtk), k_(k), l_(l), fAll_(fAll), pStats_(pStats) {}

  std::vector<Lsv_KlCut> Run() {
    abctime clk = Abc_Clock();
    Lsv_EnumerateLeaves(pNtk_, k_, cuts_);
    if (pStats_) {
      for (const auto& nodeCuts : cuts_) pStats_->nCuts += nodeCuts.size();
      pStats_->cutSeconds = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
      printf("[kl] cut enumeration: %lld cuts, %.2f s\n", pStats_->nCuts,
             pStats_->cutSeconds);
      fflush(stdout);
    }
    clk = Abc_Clock();
    const int nObjs = Abc_NtkObjNumMax(pNtk_);
    inU_.assign(nObjs, 0);
    inV_.assign(nObjs, 0);
    visited_.assign(nObjs, 0);
    hit_.assign(nObjs, 0);
    seen_.assign(nObjs, 0);

    PrepareRoots();
    leafStack_.assign(1, std::vector<int>());
    Grow(0, 0);
    if (pStats_) {
      pStats_->searchSeconds = 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC;
    }

    std::vector<Lsv_KlCut> out;
    out.reserve(found_.size());
    // found_ is keyed by sorted (roots, leaves), so the output is sorted.
    for (const auto& entry : found_) {
      out.push_back({entry.first.first, entry.first.second, entry.second});
    }
    return out;
  }

 private:
  // Unique stamp values let the mark arrays be reused without clearing.
  uint64_t NewStamp() { return ++stamp_; }

  // Candidate roots and their non-trivial cuts, largest cone first.
  void PrepareRoots() {
    std::vector<int> maxCone(Abc_NtkObjNumMax(pNtk_), 0);
    rootCuts_.assign(Abc_NtkObjNumMax(pNtk_), {});
    Abc_Obj_t* pObj;
    int i;
    Abc_AigForEachAnd(pNtk_, pObj, i) {
      const int v = Abc_ObjId(pObj);
      std::vector<std::pair<int, const std::vector<int>*>>& list = rootCuts_[v];
      for (const std::vector<int>& cut : cuts_[v]) {
        if (cut.size() == 1 && cut[0] == v) {
          continue;  // trivial cut: v cannot be its own leaf
        }
        list.push_back({ConeSize(v, cut), &cut});
      }
      if (list.empty()) {
        continue;
      }
      std::stable_sort(list.begin(), list.end(),
                       [](const auto& a, const auto& b) { return a.first > b.first; });
      maxCone[v] = list[0].first;
      order_.push_back(v);
    }
    std::stable_sort(order_.begin(), order_.end(), [&](int a, int b) {
      return maxCone[a] != maxCone[b] ? maxCone[a] > maxCone[b] : a < b;
    });
    for (int v : order_) orderMaxCone_.push_back(maxCone[v]);
    if (pStats_ && !order_.empty()) {
      const size_t n = orderMaxCone_.size();
      printf("[kl] max cone per root: max %d, p99 %d, p90 %d, median %d\n",
             orderMaxCone_[0], orderMaxCone_[n / 100], orderMaxCone_[n / 10],
             orderMaxCone_[n / 2]);
      fflush(stdout);
    }
  }

  // Number of AND nodes reachable from v without entering cut (v included).
  int ConeSize(int v, const std::vector<int>& cut) {
    const uint64_t sCut = NewStamp();
    for (int u : cut) inU_[u] = sCut;
    const uint64_t sSeen = NewStamp();
    int count = 0;
    std::vector<int> stack = {v};
    while (!stack.empty()) {
      const int id = stack.back();
      stack.pop_back();
      if (inU_[id] == sCut || seen_[id] == sSeen) {
        continue;
      }
      seen_[id] = sSeen;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, id);
      if (!Abc_AigNodeIsAnd(pObj)) {
        continue;
      }
      count++;
      stack.push_back(Abc_ObjFaninId0(pObj));
      stack.push_back(Abc_ObjFaninId1(pObj));
    }
    return count;
  }

  // Roots are added in order_ position order, so each root set is built
  // once. coneSum bounds the size of any cut with the current roots; the
  // bound arithmetic is 64-bit so huge cones cannot overflow it.
  void Grow(size_t start, int64_t coneSum) {
    if (!roots_.empty() && (fAll_ || coneSum >= best_)) {
      Check();
    }
    const int slots = l_ - (int)roots_.size();
    if (slots == 0) {
      return;
    }
    // Copy: leafStack_ grows below, which may move its elements.
    const std::vector<int> leaves = leafStack_.back();
    for (size_t i = start; i < order_.size(); i++) {
      if (!fAll_ && coneSum + (int64_t)slots * orderMaxCone_[i] < best_) {
        break;  // later roots have no larger cones
      }
      const int v = order_[i];
      // Leaves only grow, so a root that is already a leaf stays invalid.
      if (std::binary_search(leaves.begin(), leaves.end(), v)) {
        continue;
      }
      const int nextMax = i + 1 < order_.size() ? orderMaxCone_[i + 1] : 0;
      for (const auto& entry : rootCuts_[v]) {
        const int cone = entry.first;
        const std::vector<int>& cut = *entry.second;
        if (!fAll_ && coneSum + cone + (int64_t)(slots - 1) * nextMax < best_) {
          break;  // later cuts of v have no larger cones
        }
        if (HitsRoot(cut)) {
          continue;
        }
        std::vector<int> merged;
        merged.reserve(leaves.size() + cut.size());
        std::set_union(leaves.begin(), leaves.end(), cut.begin(), cut.end(),
                       std::back_inserter(merged));
        if ((int)merged.size() > k_) {
          continue;
        }
        roots_.push_back(v);
        leafStack_.push_back(std::move(merged));
        Grow(i + 1, coneSum + cone);
        leafStack_.pop_back();
        roots_.pop_back();
      }
    }
  }

  bool HitsRoot(const std::vector<int>& cut) const {
    for (int r : roots_) {
      if (std::binary_search(cut.begin(), cut.end(), r)) {
        return true;
      }
    }
    return false;
  }

  void Check() {
    const std::vector<int>& leaves = leafStack_.back();
    int size = 0;
    if (pStats_) pStats_->nCandidates++;
    if (!Verify(leaves, &size)) {
      return;
    }
    if (pStats_) {
      pStats_->nValid++;
      if (size > best_ && !fAll_) {
        printf("[kl] best size %d after %lld candidates\n", size,
               pStats_->nCandidates);
        fflush(stdout);
      }
    }
    if (!fAll_) {
      if (size < best_) {
        return;
      }
      if (size > best_) {
        best_ = size;
        found_.clear();
      }
    }
    std::vector<int> sortedRoots = roots_;
    std::sort(sortedRoots.begin(), sortedRoots.end());
    found_.emplace(std::make_pair(std::move(sortedRoots), leaves), size);
  }

  // Checks (K2)-(K4) for (leaves, roots_); (K1) holds by construction.
  bool Verify(const std::vector<int>& leaves, int* pSize) {
    const uint64_t sU = NewStamp();
    for (int u : leaves) inU_[u] = sU;
    const uint64_t sV = NewStamp();
    for (int v : roots_) inV_[v] = sV;

    // (K2): walk from the roots towards the PIs, stopping at leaves. Passing
    // through another root is allowed; only leaves stop the walk.
    const uint64_t sVis = NewStamp();
    std::vector<int> interior;
    std::vector<int> stack(roots_.begin(), roots_.end());
    while (!stack.empty()) {
      const int id = stack.back();
      stack.pop_back();
      if (inU_[id] == sU) {
        hit_[id] = sVis;
        continue;
      }
      if (visited_[id] == sVis) {
        continue;
      }
      visited_[id] = sVis;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, id);
      if (Abc_ObjIsCi(pObj)) {
        return false;  // a path reaches a PI without meeting a leaf
      }
      if (Abc_AigNodeIsConst(pObj)) {
        continue;  // no path to a PI goes through the constant
      }
      if (inV_[id] != sV) {
        interior.push_back(id);
      }
      stack.push_back(Abc_ObjFaninId0(pObj));
      stack.push_back(Abc_ObjFaninId1(pObj));
    }

    // (K3): every leaf is reached, and below it some PI is reachable
    // without meeting another leaf.
    for (int u : leaves) {
      if (hit_[u] != sVis || !ReachesPiAvoidingLeaves(u, sU)) {
        return false;
      }
    }

    // (K4): interior fanouts stay inside interior U roots. A PO is a fanout
    // object that is never visited, so this also rejects interior PO drivers.
    for (int w : interior) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, w);
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) {
        if (visited_[Abc_ObjId(pFanout)] != sVis) {
          return false;
        }
      }
    }

    *pSize = (int)roots_.size() + (int)interior.size();
    return true;
  }

  bool ReachesPiAvoidingLeaves(int u, uint64_t sU) {
    Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk_, u);
    if (Abc_ObjIsCi(pLeaf)) {
      return true;
    }
    if (Abc_AigNodeIsConst(pLeaf)) {
      return false;
    }
    const uint64_t sSeen = NewStamp();
    std::vector<int> stack = {Abc_ObjFaninId0(pLeaf), Abc_ObjFaninId1(pLeaf)};
    while (!stack.empty()) {
      const int id = stack.back();
      stack.pop_back();
      if (inU_[id] == sU || seen_[id] == sSeen) {
        continue;
      }
      seen_[id] = sSeen;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, id);
      if (Abc_ObjIsCi(pObj)) {
        return true;
      }
      if (Abc_AigNodeIsConst(pObj)) {
        continue;
      }
      stack.push_back(Abc_ObjFaninId0(pObj));
      stack.push_back(Abc_ObjFaninId1(pObj));
    }
    return false;
  }

  Abc_Ntk_t* pNtk_;
  int k_;
  int l_;
  int fAll_;
  Lsv_KlStats* pStats_;
  std::vector<std::vector<std::vector<int>>> cuts_;
  // rootCuts_[v]: (cone size, cut) for every non-trivial cut, largest first.
  std::vector<std::vector<std::pair<int, const std::vector<int>*>>> rootCuts_;
  std::vector<int> order_;         // candidate roots, largest max cone first
  std::vector<int> orderMaxCone_;  // largest cone of order_[i]
  std::vector<int> roots_;
  std::vector<std::vector<int>> leafStack_;  // leafStack_[d]: union after d roots
  // 64-bit stamps: billions of candidates must not wrap around.
  std::vector<uint64_t> inU_, inV_, visited_, hit_, seen_;
  uint64_t stamp_ = 0;
  int best_ = 0;
  std::map<std::pair<std::vector<int>, std::vector<int>>, int> found_;
};

}  // namespace

std::vector<Lsv_KlCut> Lsv_EnumerateKlCuts(Abc_Ntk_t* pNtk, int k, int l,
                                           int fAll, Lsv_KlStats* pStats) {
  KlEnumerator enumerator(pNtk, k, l, fAll, pStats);
  return enumerator.Run();
}
