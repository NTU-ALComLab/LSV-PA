#ifndef LSV_CUT_H
#define LSV_CUT_H

#include "base/abc/abc.h"
#include "base/main/main.h"

#include <vector>

int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv);
int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

// cuts[nodeId] holds the irredundant k-feasible cuts of that node.
// Entries are sorted leaf-id lists. AND nodes include the trivial cut.
void Lsv_EnumerateKFeasibleCuts(Abc_Ntk_t* pNtk, int k,
                                std::vector<std::vector<std::vector<int>>>& cuts);

#endif
