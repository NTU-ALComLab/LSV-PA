#ifndef LSV_CUT_H
#define LSV_CUT_H

#include "base/abc/abc.h"

#include <vector>

// AND nodes in topological order (fanins first). Object ids are usually
// topological after strash, but other commands can break that.
std::vector<Abc_Obj_t*> Lsv_TopoAnds(Abc_Ntk_t* pNtk);

// cuts[id] lists every cut of object id with at most k leaves, including the
// trivial cut {id}. Each cut is a sorted vector of object ids.
void Lsv_EnumerateLeaves(Abc_Ntk_t* pNtk, int k,
                         std::vector<std::vector<std::vector<int>>>& cuts);

// Enumerate k-feasible cuts of every internal AND and print truth tables.
void Lsv_PrintCutTruth(Abc_Ntk_t* pNtk, int k);

// Same cuts, printing the ROBDD node count of each cut.
void Lsv_PrintCutBddSize(Abc_Ntk_t* pNtk, int k);

#endif
