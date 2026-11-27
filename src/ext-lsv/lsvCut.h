#ifndef LSV_CUT_H
#define LSV_CUT_H

#include "base/abc/abc.h"

#include <cstdint>
#include <functional>
#include <vector>

namespace lsv {

constexpr int kMaxCutLeaves = 6;  // 2^6 assignments fit in one uint64_t.

// Only the first leafCount entries are used, in ascending node-ID order.
struct LsvCut {
  int leafCount = 0;
  int leaves[kMaxCutLeaves] = {};
};

using CutList = std::vector<LsvCut>;

// Visit each AND in topological order. Cut lists include the unit cut and
// remain valid for the duration of the callback. A visitor may prune the
// list before it is propagated to fanouts.
using CutVisitor = std::function<bool(Abc_Obj_t*, CutList&)>;
int EnumerateCuts(Abc_Ntk_t* network, int maxLeaves, const CutVisitor& visit);

bool EvaluateTruthTable(Abc_Obj_t* root, const LsvCut& cut, uint64_t& table);

}  // namespace lsv

#endif
