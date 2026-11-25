#ifndef LSV_KL_FLEX_H
#define LSV_KL_FLEX_H

#include "lsvKlCut.h"

// masks[u] has bit c set exactly when forcing roots to c preserves every PO
// for every PI assignment producing u. The smallest node ID is the MSB.
bool Lsv_ComputeKlFlex(Abc_Ntk_t *pNtk, const Lsv_KlCut &cut,
                       std::vector<unsigned> &masks);
bool Lsv_RunKlFlex(Abc_Ntk_t *pNtk, int k, int l);

#endif
