#ifndef LSV_PA2_LSVKL_H
#define LSV_PA2_LSVKL_H

#include <vector>

#include "base/abc/abc.h"

// A KL cut (U, V). Both lists hold node IDs in ascending order.
struct Lsv_KlCut_t {
  std::vector<int> roots;   // V
  std::vector<int> leaves;  // U

  bool operator<(const Lsv_KlCut_t& o) const {
    return roots != o.roots ? roots < o.roots : leaves < o.leaves;
  }
  bool operator==(const Lsv_KlCut_t& o) const {
    return roots == o.roots && leaves == o.leaves;
  }
};

// Collects every KL cut of maximum size with |U| <= k (k <= 6) and |V| <= l,
// sorted. Returns that size, or 0 if the network has no KL cut.
int Lsv_NtkMaxKlCuts(Abc_Ntk_t* pNtk, int k, int l,
                     std::vector<Lsv_KlCut_t>& result, int fVerbose = 0);

// flex[i][u] = bit mask of A(u) for cuts[i], u = 0 .. 2^|U| - 1. Bit c is set
// iff the root value c is allowed. Leaf 0 / root 0 is the most significant
// bit. All cuts share one random simulation of the network; fSimulate = 0
// answers everything with SAT (for testing).
void Lsv_KlCutsFlex(Abc_Ntk_t* pNtk, const std::vector<Lsv_KlCut_t>& cuts,
                    std::vector<std::vector<unsigned> >& flex,
                    int fSimulate = 1);

// Reference versions that follow the definitions literally: they try every
// (U, V) and every PI assignment. Only for tiny networks (used for testing).
int Lsv_NtkMaxKlCutsBrute(Abc_Ntk_t* pNtk, int k, int l,
                          std::vector<Lsv_KlCut_t>& result);
void Lsv_KlCutFlexBrute(Abc_Ntk_t* pNtk, const Lsv_KlCut_t& cut,
                        std::vector<unsigned>& flex);

#endif
