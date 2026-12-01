#ifndef LSV_CUTS_H
#define LSV_CUTS_H

#include "base/abc/abc.h"

#include <vector>

// A single-root cut represented by its leaves, sorted in ascending ID order.
struct Lsv_Cut {
  int cut_nodes[6] = {};
  int cut_size = 0;
};

using Lsv_CutTable = std::vector<std::vector<Lsv_Cut>>;

// Merge sorted leaf sets. Returns false if the union has more than k leaves.
// The result is valid only on success and must not alias either input.
bool Lsv_CutMerge(const Lsv_Cut& c0, const Lsv_Cut& c1, int k, Lsv_Cut& cut);

// Enumerate single-root cuts, including trivial cuts, for a strashed AIG.
// Indexed by original node ID. Requires 2 <= k <= 6.
void Lsv_NtkEnumerateCuts(Abc_Ntk_t* pNtk, int k, Lsv_CutTable& cuts);

#endif  // LSV_CUTS_H
