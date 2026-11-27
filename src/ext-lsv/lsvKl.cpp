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
class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* pNtk, int k, int l, int fAll)
      : pNtk_(pNtk), k_(k), l_(l), fAll_(fAll) {}

  std::vector<Lsv_KlCut> Run() {
    Lsv_EnumerateLeaves(pNtk_, k_, cuts_);
    const int nObjs = Abc_NtkObjNumMax(pNtk_);
    inU_.assign(nObjs, 0);
    inV_.assign(nObjs, 0);
    visited_.assign(nObjs, 0);
    hit_.assign(nObjs, 0);
    seen_.assign(nObjs, 0);

    Abc_Obj_t* pObj;
    int i;
    Abc_AigForEachAnd(pNtk_, pObj, i) { ands_.push_back(Abc_ObjId(pObj)); }
    std::sort(ands_.begin(), ands_.end());

    leafStack_.assign(1, std::vector<int>());
    Grow(0);

    std::vector<Lsv_KlCut> out;
    out.reserve(found_.size());
    for (const auto& entry : found_) {
      out.push_back({entry.first.first, entry.first.second, entry.second});
    }
    return out;
  }

 private:
  // Unique stamp values let the mark arrays be reused without clearing.
  uint64_t NewStamp() { return ++stamp_; }

  // Add roots in ascending id order so each root set is built once.
  void Grow(size_t start) {
    if (!roots_.empty()) {
      Check();
    }
    if ((int)roots_.size() == l_) {
      return;
    }
    // Copy: leafStack_ grows below, which may move its elements.
    const std::vector<int> leaves = leafStack_.back();
    for (size_t i = start; i < ands_.size(); i++) {
      const int v = ands_[i];
      // Leaves only grow, so a root that is already a leaf stays invalid.
      if (std::binary_search(leaves.begin(), leaves.end(), v)) {
        continue;
      }
      for (const std::vector<int>& cut : cuts_[v]) {
        if (cut.size() == 1 && cut[0] == v) {
          continue;  // trivial cut: v cannot be its own leaf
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
        Grow(i + 1);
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
    if (!Verify(leaves, &size)) {
      return;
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
    found_.emplace(std::make_pair(roots_, leaves), size);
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
  std::vector<std::vector<std::vector<int>>> cuts_;
  std::vector<int> ands_;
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
                                           int fAll) {
  KlEnumerator enumerator(pNtk, k, l, fAll);
  return enumerator.Run();
}
