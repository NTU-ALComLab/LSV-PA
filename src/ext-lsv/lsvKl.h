#ifndef LSV_KL_H
#define LSV_KL_H

#include "base/abc/abc.h"

#include <vector>

// A KL cut (U, V): V are the roots, U the leaves, both sorted by object id.
struct Lsv_KlCut {
  std::vector<int> roots;
  std::vector<int> leaves;
  int size;  // |V| + |interior|
};

// Enumerate KL cuts with |U| <= k and |V| <= l (PA2, Definition 1).
// If fAll is 0, only the cuts of maximum size are returned; otherwise every
// KL cut is returned. The result is sorted by (roots, leaves).
std::vector<Lsv_KlCut> Lsv_EnumerateKlCuts(Abc_Ntk_t* pNtk, int k, int l,
                                           int fAll);

#endif
