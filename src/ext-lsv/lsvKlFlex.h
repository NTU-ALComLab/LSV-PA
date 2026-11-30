#ifndef LSV_KL_FLEX_H
#define LSV_KL_FLEX_H

#include "base/abc/abc.h"

#include <vector>

struct Lsv_KlCut {
  std::vector<int> leaves;    // U: original node IDs, sorted ascending.
  std::vector<int> roots;     // V: original node IDs, sorted ascending.
  std::vector<int> interior;  // I(U,V): excludes all leaves and roots.

  int size() const {
    return static_cast<int>(roots.size() + interior.size());
  }
};

// Run PA2 on a combinational strashed AIG. Returns 0 on success, 1 on error.
int Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l);

#endif  // LSV_KL_FLEX_H
