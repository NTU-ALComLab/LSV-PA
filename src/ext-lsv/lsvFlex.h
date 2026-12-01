#ifndef LSV_FLEX_H
#define LSV_FLEX_H

#include "base/abc/abc.h"
#include "ext-lsv/lsvKl.h"

#include <cstdint>
#include <vector>

// Computes the flexibility of a KL cut (PA2, Definition 4).
// On success, masks[u] (u in [0, 2^|U|)) has bit c set iff c is in A(u).
// Leaf and root values are read MSB-first in ascending id order.
// Returns false if the SAT solver could not decide a query.
bool Lsv_ComputeFlexibility(Abc_Ntk_t* pNtk, const Lsv_KlCut& cut,
                            std::vector<uint64_t>& masks);

#endif
