#pragma once
#include "base/abc/abc.h"
#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <vector>

// Fixed-capacity sorted node-ID set (at most 6 IDs for PA1/PA2 cuts and roots).
// Stack-allocated (40 bytes) with a 64-bit bloom signature for O(1) filtering.
struct Lsv_Cut {
  uint64_t sig = 0;
  int data[6];
  uint8_t len = 0;

  Lsv_Cut() = default;
  Lsv_Cut(std::initializer_list<int> init) {
    for (int id : init) push_back(id);
  }

  void clear() {
    sig = 0;
    len = 0;
  }
  void reserve(size_t) {}

  void push_back(int id) {
    data[len++] = id;
    sig |= uint64_t(1) << (static_cast<unsigned>(id) & 63u);
  }

  void insert_sorted(int id) {
    uint8_t pos = len;
    while (pos > 0 && data[pos - 1] > id) {
      data[pos] = data[pos - 1];
      --pos;
    }
    data[pos] = id;
    ++len;
    sig |= uint64_t(1) << (static_cast<unsigned>(id) & 63u);
  }

  size_t size() const { return len; }
  bool empty() const { return len == 0; }
  int operator[](size_t i) const { return data[i]; }
  int& operator[](size_t i) { return data[i]; }
  const int* begin() const { return data; }
  const int* end() const { return data + len; }
  int* begin() { return data; }
  int* end() { return data + len; }

  bool operator==(const Lsv_Cut& o) const {
    if (len != o.len || sig != o.sig) return false;
    for (uint8_t i = 0; i < len; ++i)
      if (data[i] != o.data[i]) return false;
    return true;
  }
  bool operator!=(const Lsv_Cut& o) const { return !(*this == o); }
  bool operator<(const Lsv_Cut& o) const {
    uint8_t m = len < o.len ? len : o.len;
    for (uint8_t i = 0; i < m; ++i)
      if (data[i] != o.data[i]) return data[i] < o.data[i];
    return len < o.len;
  }
};

typedef std::vector<Lsv_Cut> Lsv_CutSet;

struct Lsv_CutHash {
  size_t operator()(const Lsv_Cut& cut) const {
    uint64_t h = cut.sig * 0x9e3779b97f4a7c15ULL + cut.len;
    for (uint8_t i = 0; i < cut.len; ++i) {
      uint64_t x = static_cast<uint32_t>(cut.data[i]);
      h ^= (x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    }
    return static_cast<size_t>(h);
  }
};

inline bool Lsv_CutContains(const Lsv_Cut& cut, int id) {
  if (!((cut.sig >> (static_cast<unsigned>(id) & 63u)) & 1u)) return false;
  for (uint8_t i = 0; i < cut.len; ++i)
    if (cut.data[i] == id) return true;
  return false;
}

// Returns true iff every element of `small` appears in `big`.
inline bool Lsv_CutSubsumes(const Lsv_Cut& small, const Lsv_Cut& big) {
  if (small.len > big.len) return false;
  if (small.sig & ~big.sig) return false;
  uint8_t i = 0, j = 0;
  while (i < small.len && j < big.len) {
    int a = small.data[i], b = big.data[j];
    if (a == b) {
      ++i;
      ++j;
    } else if (a > b) {
      ++j;
    } else {
      return false;
    }
  }
  return i == small.len;
}

// Merges two sorted cuts into `out` (sorted, no duplicate leaves).
// Returns false if the union has more than k leaves.
inline bool Lsv_CutMerge(const Lsv_Cut& a, const Lsv_Cut& b, int k,
                         Lsv_Cut& out) {
  uint64_t sig = a.sig | b.sig;
  if (__builtin_popcountll(sig) > k) return false;
  uint8_t i = 0, j = 0, n = 0;
  while (i < a.len && j < b.len) {
    int va = a.data[i], vb = b.data[j];
    int v = va < vb ? va : vb;
    i += (va <= vb);
    j += (vb <= va);
    if (n == k) return false;
    out.data[n++] = v;
  }
  if (int(n) + int(a.len - i) + int(b.len - j) > k) return false;
  while (i < a.len) out.data[n++] = a.data[i++];
  while (j < b.len) out.data[n++] = b.data[j++];
  out.len = n;
  out.sig = sig;
  return true;
}

// Enumerates all non-dominated k-feasible cuts of every node in topological order.
inline void Lsv_NtkEnumerateCuts(Abc_Ntk_t* pNtk, int k,
                                 std::vector<Lsv_CutSet>& vCuts) {
  vCuts.assign(Abc_NtkObjNumMax(pNtk), Lsv_CutSet());
  vCuts[Abc_ObjId(Abc_AigConst1(pNtk))].push_back({});
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i)
    vCuts[pObj->Id].push_back({pObj->Id});

  Vec_Ptr_t* order = Abc_NtkDfs(pNtk, 1);
  std::vector<Lsv_Cut> byLen[7];
  std::vector<uint64_t> sigByLen[7];
  for (int s = 0; s <= k; ++s) {
    byLen[s].reserve(256);
    sigByLen[s].reserve(256);
  }

  Lsv_Cut merged;
  Vec_PtrForEachEntry(Abc_Obj_t*, order, pObj, i) {
    for (int s = 0; s <= k; ++s) {
      byLen[s].clear();
      sigByLen[s].clear();
    }
    const auto& cuts0 = vCuts[Abc_ObjFaninId0(pObj)];
    const auto& cuts1 = vCuts[Abc_ObjFaninId1(pObj)];
    for (const auto& a : cuts0) {
      for (const auto& b : cuts1) {
        if (!Lsv_CutMerge(a, b, k, merged)) continue;
        const uint64_t mSig = merged.sig;
        const uint64_t invSig = ~mSig;
        bool dominated = false;
        for (int s = 0; s <= int(merged.len) && !dominated; ++s) {
          const uint64_t* sigs = sigByLen[s].data();
          const size_t cnt = sigByLen[s].size();
          for (size_t idx = 0; idx < cnt; ++idx) {
            if ((sigs[idx] & invSig) == 0 && Lsv_CutSubsumes(byLen[s][idx], merged)) {
              dominated = true;
              break;
            }
          }
        }
        if (dominated) continue;

        for (int s = int(merged.len) + 1; s <= k; ++s) {
          auto& vec = byLen[s];
          auto& sigs = sigByLen[s];
          for (size_t idx = 0; idx < sigs.size();) {
            if ((mSig & ~sigs[idx]) == 0 && Lsv_CutSubsumes(merged, vec[idx])) {
              sigs[idx] = sigs.back();
              sigs.pop_back();
              vec[idx] = vec.back();
              vec.pop_back();
            } else {
              ++idx;
            }
          }
        }
        sigByLen[merged.len].push_back(mSig);
        byLen[merged.len].push_back(merged);
      }
    }

    size_t total = 1;
    for (int s = 0; s <= k; ++s) total += byLen[s].size();
    auto& cuts = vCuts[pObj->Id];
    cuts.reserve(total);
    cuts.push_back({pObj->Id});
    for (int s = 0; s <= k; ++s)
      cuts.insert(cuts.end(), byLen[s].begin(), byLen[s].end());
  }
  Vec_PtrFree(order);
}
