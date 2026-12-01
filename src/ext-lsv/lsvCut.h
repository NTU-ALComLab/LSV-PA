#ifndef LSV_CUT_H
#define LSV_CUT_H

// Cut representation shared by the PA1 commands (lsvCmd.cpp) and the KL cut
// flexibility command of PA2 (lsvKlFlex.cpp).

#include <string.h>

#include <vector>

// The truth table of a k-feasible cut has 2^k bits and is kept in a uint64_t,
// so k cannot exceed 6.
#define LSV_CUT_MAX_K 6

// A cut is its leaf node IDs, sorted ascending so that merging two cuts is a
// plain ordered merge and printing needs no extra sorting. The leaves live in a
// fixed array rather than a vector: a cut never has more than LSV_CUT_MAX_K of
// them, and the enumeration builds tens of millions of these, so one heap
// allocation per cut would dominate the run time. uSign is a cheap superset
// signature -- bit (id % 32) per leaf -- used to reject unequal cuts without
// comparing the leaves.
struct Lsv_Cut_t {
  unsigned uSign;
  int nLeaves;
  int pLeaves[LSV_CUT_MAX_K];
};
typedef std::vector<Lsv_Cut_t> Lsv_CutSet_t;

inline void Lsv_CutSetTrivial(Lsv_Cut_t& c, int id) {
  c.uSign = 1u << (id & 31);
  c.nLeaves = 1;
  c.pLeaves[0] = id;
}

// Ordered merge of two cuts that bails out as soon as the union cannot fit in k
// leaves, so pairs that will be rejected cost almost nothing. Returns false when
// the union is too large.
inline bool Lsv_CutMerge(const Lsv_Cut_t& c0, const Lsv_Cut_t& c1, int k,
                         Lsv_Cut_t& r) {
  unsigned uSign = c0.uSign | c1.uSign;
  int i = 0, j = 0, n = 0;
  // Distinct leaves may collide in the signature, so its population count is a
  // lower bound on the size of the union: too many bits means the merge cannot
  // fit and the loop below can be skipped entirely.
  if (__builtin_popcount(uSign) > k) return false;
  while (i < c0.nLeaves && j < c1.nLeaves) {
    if (n == k) return false;
    if (c0.pLeaves[i] < c1.pLeaves[j])
      r.pLeaves[n++] = c0.pLeaves[i++];
    else if (c0.pLeaves[i] > c1.pLeaves[j])
      r.pLeaves[n++] = c1.pLeaves[j++];
    else
      r.pLeaves[n++] = c0.pLeaves[i++], j++;
  }
  while (i < c0.nLeaves) {
    if (n == k) return false;
    r.pLeaves[n++] = c0.pLeaves[i++];
  }
  while (j < c1.nLeaves) {
    if (n == k) return false;
    r.pLeaves[n++] = c1.pLeaves[j++];
  }
  r.nLeaves = n;
  r.uSign = uSign;  // the union's signature is the OR of the two
  return true;
}

inline bool Lsv_CutSetHas(const Lsv_CutSet_t& v, const Lsv_Cut_t& c) {
  for (size_t i = 0; i < v.size(); ++i)
    if (v[i].uSign == c.uSign && v[i].nLeaves == c.nLeaves &&
        !memcmp(v[i].pLeaves, c.pLeaves, c.nLeaves * sizeof(int)))
      return true;
  return false;
}

// True if every leaf of a is also a leaf of b.
inline bool Lsv_CutIsSubset(const Lsv_Cut_t& a, const Lsv_Cut_t& b) {
  int i, j = 0;
  if (a.nLeaves > b.nLeaves || (a.uSign & ~b.uSign)) return false;
  for (i = 0; i < a.nLeaves; ++i) {
    while (j < b.nLeaves && b.pLeaves[j] < a.pLeaves[i]) ++j;
    if (j == b.nLeaves || b.pLeaves[j] != a.pLeaves[i]) return false;
    ++j;
  }
  return true;
}

#endif
