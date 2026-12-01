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

// Optional counters for lsv_kl_flex -v.
struct Lsv_KlStats {
  long long nCuts = 0;        // per-node cuts from the PA1 enumeration
  long long nCandidates = 0;  // (U, V) pairs checked against K2-K4
  long long nValid = 0;       // of those, KL cuts
  double cutSeconds = 0;
  double searchSeconds = 0;
};

// Enumerate KL cuts with |U| <= k and |V| <= l (PA2, Definition 1).
// If fAll is 0, only the cuts of maximum size are returned; otherwise every
// KL cut is returned. The result is sorted by (roots, leaves).
// If pStats is given, it is filled and the cut-enumeration line is printed
// as soon as that phase ends (so it shows even if the search is cut short).
std::vector<Lsv_KlCut> Lsv_EnumerateKlCuts(Abc_Ntk_t* pNtk, int k, int l,
                                           int fAll,
                                           Lsv_KlStats* pStats = nullptr);

#endif
