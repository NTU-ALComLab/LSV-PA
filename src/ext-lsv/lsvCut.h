#ifndef LSV_CUT_H
#define LSV_CUT_H

#include "base/main/main.h"

#include <vector>

// Leaf sets are sorted by ABC object ID.
using Lsv_Cut = std::vector<int>;
bool Lsv_MergeCuts(const Lsv_Cut& left, const Lsv_Cut& right,
                   unsigned cut_limit, Lsv_Cut& merged);
bool Lsv_EnumerateCuts(Abc_Ntk_t* network, unsigned cut_limit,
                       std::vector<std::vector<Lsv_Cut>>& cuts_by_node);

int Lsv_CommandCutTt(Abc_Frame_t* frame, int argc, char** argv);
int Lsv_CommandCutBddSize(Abc_Frame_t* frame, int argc, char** argv);
int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv);

#endif
