#pragma once
#include "base/abc/abc.h"
#include <algorithm>
#include <vector>

// A cut is a list of leaf object IDs, kept sorted ascending (at most 6 leaves).
typedef std::vector<int> Lsv_Cut;
typedef std::vector<Lsv_Cut> Lsv_CutSet;

// Merges two sorted cuts into pOut (sorted, no duplicate leaves).
// Returns false if the union has more than k leaves.
static bool Lsv_CutMerge(const Lsv_Cut& a, const Lsv_Cut& b, int k,
                         Lsv_Cut& out) {
  size_t i = 0, j = 0;
  out.clear();
  while (i < a.size() && j < b.size()) {
    if (a[i] < b[j]) {
      out.push_back(a[i]);
      i++;
    } else if (a[i] > b[j]) {
      out.push_back(b[j]);
      j++;
    } else {
      out.push_back(a[i]);
      i++;
      j++;
    }
    if (int(out.size()) > k) return false;
  }
  while (i < a.size()) {
    out.push_back(a[i]);
    i++;
    if (int(out.size()) > k) return false;
  }
  while (j < b.size()) {
    out.push_back(b[j]);
    j++;
    if (int(out.size()) > k) return false;
  }
  return true;
}

// Adds cut c to the set unless an existing cut is a subset of c (this also
// covers duplicates). Cuts already in the set that are supersets of c are
// removed.
static void Lsv_CutSetAdd(Lsv_CutSet& set, const Lsv_Cut& c) {
  for (auto it = set.begin(); it != set.end();) {
    const Lsv_Cut& existing = *it;
    // Check if existing cut is a subset of c
    bool existing_subset = std::includes(c.begin(), c.end(), existing.begin(), existing.end());
    // Check if c is a subset of existing cut
    bool c_subset = std::includes(existing.begin(), existing.end(), c.begin(), c.end());
    if (existing_subset) {
      return; // c is dominated by an existing cut
    } else if (c_subset) {
      it = set.erase(it); // remove the dominated existing cut
    } else {
      ++it;
    }
  }
  set.push_back(c);
}

// DFS also handles strashed networks whose object IDs are not topological.
static void Lsv_NtkEnumerateCuts(Abc_Ntk_t* pNtk, int k,
                                 std::vector<Lsv_CutSet>& vCuts) {
  vCuts.assign(Abc_NtkObjNumMax(pNtk), Lsv_CutSet());
  vCuts[Abc_ObjId(Abc_AigConst1(pNtk))].push_back({});
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i)
    vCuts[pObj->Id].push_back({pObj->Id});
  Vec_Ptr_t* order = Abc_NtkDfs(pNtk, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, order, pObj, i) {
    auto& cuts = vCuts[pObj->Id];
    cuts.push_back({pObj->Id});
    Lsv_Cut merged;
    for (const auto& a : vCuts[Abc_ObjFaninId0(pObj)])
      for (const auto& b : vCuts[Abc_ObjFaninId1(pObj)])
        if (Lsv_CutMerge(a, b, k, merged)) Lsv_CutSetAdd(cuts, merged);
  }
  Vec_PtrFree(order);
}
