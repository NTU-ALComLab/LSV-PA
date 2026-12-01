#ifndef LSV_KL_CUT_H
#define LSV_KL_CUT_H

#include "lsvCut.h"

struct Lsv_KlCut
{
  Cut roots;
  Cut leaves;
  Cut interior;

  int size() const { return static_cast<int>(roots.size() + interior.size()); }
};

// Keep every maximum cut. Node IDs always refer to the original network.
bool Lsv_FindMaxKlCuts(Abc_Ntk_t *pNtk, int k, int l,
                       std::vector<Lsv_KlCut> &maximumCuts);
bool Lsv_RunMaxKlCuts(Abc_Ntk_t *pNtk, int k, int l);

#endif
