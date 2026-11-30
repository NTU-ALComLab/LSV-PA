#include "base/abc/abc.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <memory>
#include <set>
#include <utility>
#include <vector>

namespace {

using NodeIds = std::vector<int>;
using LeafSets = std::set<NodeIds>;

struct KlCut {
  NodeIds roots;
  NodeIds leaves;
};

bool Contains(const NodeIds& ids, int id) {
  return std::binary_search(ids.begin(), ids.end(), id);
}

bool MergeLeaves(const NodeIds& a, const NodeIds& b, size_t limit,
                 NodeIds& merged) {
  merged.clear();
  auto left = a.begin();
  auto right = b.begin();
  while (left != a.end() || right != b.end()) {
    if (merged.size() == limit) return false;
    if (right == b.end() || (left != a.end() && *left < *right)) {
      merged.push_back(*left++);
    } else {
      if (left != a.end() && *left == *right) ++left;
      merged.push_back(*right++);
    }
  }
  return true;
}

class KlCutSearch {
 public:
  KlCutSearch(Abc_Ntk_t* network, const NodeIds& ands, int k, int l)
      : network_(network), k_(k), l_(l),
        cuts_(Abc_NtkObjNumMax(network)), fanins_(cuts_.size(), {-1, -1}),
        visited_(cuts_.size()), blocked_(cuts_.size()) {
    Abc_Obj_t* pi;
    int i;
    Abc_NtkForEachPi(network_, pi, i) cuts_[pi->Id].insert({pi->Id});
    cuts_[Abc_AigConst1(network_)->Id].insert(NodeIds{});
    NodeIds leaves;
    leaves.reserve(k_);

    for (int id : ands) {
      Abc_Obj_t* node = Abc_NtkObj(network_, id);
      fanins_[id] = {Abc_ObjFaninId0(node), Abc_ObjFaninId1(node)};
      auto& sets = cuts_[id];
      LeafSets merged;
      for (const auto& a : cuts_[Abc_ObjFaninId0(node)]) {
        for (const auto& b : cuts_[Abc_ObjFaninId1(node)]) {
          if (MergeLeaves(a, b, k_, leaves)) merged.insert(leaves);
        }
      }

      // A leaf essential to the final cut is essential for at least one
      // root. Thus the union of minimal per-root cuts still covers every
      // possible minimal multi-root cut.
      std::vector<NodeIds> ordered(merged.begin(), merged.end());
      std::sort(ordered.begin(), ordered.end(),
                [](const NodeIds& a, const NodeIds& b) {
                  return a.size() < b.size();
                });
      for (const auto& leaves : ordered) {
        if (std::any_of(sets.begin(), sets.end(), [&](const NodeIds& kept) {
              return kept.size() < leaves.size() &&
                     std::includes(leaves.begin(), leaves.end(),
                                   kept.begin(), kept.end());
            })) continue;
        sets.insert(leaves);
        ReachesPi({id}, leaves, -1);
        candidates_.push_back({id, leaves, ReachedSize()});
      }
      sets.insert({id});
    }
    std::sort(candidates_.begin(), candidates_.end(),
              [](const RootCut& a, const RootCut& b) {
                return a.size > b.size;
              });
  }

  std::set<std::pair<NodeIds, NodeIds>> Run() {
    Combine(0, {}, {}, 0);
    return std::move(best_);
  }

 private:
  // Return whether a PI is reachable without crossing a leaf. Each
  // traversal records internal nodes reached before any leaf.
  bool ReachesPi(const NodeIds& starts, const NodeIds& leaves, int omitted) {
    for (int id : reached_) visited_[id] = false;
    reached_.clear();
    for (int leaf : leaves) blocked_[leaf] = leaf != omitted;
    stack_ = starts;
    bool reachesPi = false;
    while (!stack_.empty()) {
      int id = stack_.back();
      stack_.pop_back();
      if (visited_[id] || blocked_[id]) continue;
      visited_[id] = true;
      reached_.push_back(id);
      const auto& inputs = fanins_[id];
      if (inputs[0] != -1) {
        stack_.push_back(inputs[0]);
        stack_.push_back(inputs[1]);
      } else if (id != Abc_AigConst1(network_)->Id) {
        reachesPi = true;
        break;
      }
    }
    for (int leaf : leaves) blocked_[leaf] = false;
    return reachesPi;
  }

  struct RootCut {
    int root;
    NodeIds leaves;
    size_t size;
  };

  size_t ReachedSize() const {
    return reached_.size() - visited_[Abc_AigConst1(network_)->Id];
  }

  void SaveIfValid(const NodeIds& roots, const NodeIds& leaves, size_t size) {
    const int constant = Abc_AigConst1(network_)->Id;
    for (int id : reached_) {
      if (id == constant || Contains(roots, id)) continue;
      Abc_Obj_t* node = Abc_NtkObj(network_, id);
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(node, fanout, i) {
        if (!visited_[fanout->Id]) return;
      }
    }
    for (int leaf : leaves) {
      if (!ReachesPi(roots, leaves, leaf)) return;
    }

    if (size > bestSize_) {
      bestSize_ = size;
      best_.clear();
    }
    best_.emplace(roots, leaves);
  }

  void Combine(size_t first, const NodeIds& roots, const NodeIds& leaves,
               size_t size) {
    const size_t remaining = l_ - roots.size();
    NodeIds joinedLeaves, joinedRoots;
    joinedLeaves.reserve(k_);
    joinedRoots.reserve(roots.size() + 1);
    for (size_t i = first; i < candidates_.size(); ++i) {
      const RootCut& cut = candidates_[i];
      // Extra leaves can only shrink the part already reached. Each new
      // root can contribute at most its standalone cut size.
      if (size + remaining * cut.size < bestSize_) break;
      if (Contains(roots, cut.root) || Contains(leaves, cut.root) ||
          std::any_of(roots.begin(), roots.end(),
                      [&](int root) { return Contains(cut.leaves, root); }))
        continue;
      if (!MergeLeaves(leaves, cut.leaves, k_, joinedLeaves)) continue;

      joinedRoots = roots;
      joinedRoots.insert(std::lower_bound(joinedRoots.begin(),
                                         joinedRoots.end(), cut.root), cut.root);
      ReachesPi(joinedRoots, joinedLeaves, -1);
      const size_t joinedSize = ReachedSize();
      if (joinedSize >= bestSize_) SaveIfValid(joinedRoots, joinedLeaves, joinedSize);
      if (remaining > 1) Combine(i + 1, joinedRoots, joinedLeaves, joinedSize);
    }
  }

  Abc_Ntk_t* network_;
  size_t k_, l_;
  std::vector<LeafSets> cuts_;
  std::vector<RootCut> candidates_;
  std::vector<std::array<int, 2>> fanins_;
  std::vector<unsigned char> visited_, blocked_;
  NodeIds reached_, stack_;
  size_t bestSize_ = 0;
  std::set<std::pair<NodeIds, NodeIds>> best_;
};

Aig_Obj_t* Fanin(const std::vector<Aig_Obj_t*>& copy, Abc_Obj_t* node,
                 bool second) {
  if (second)
    return Aig_NotCond(copy[Abc_ObjFaninId1(node)], Abc_ObjFaninC1(node));
  return Aig_NotCond(copy[Abc_ObjFaninId0(node)], Abc_ObjFaninC0(node));
}

void SetAssignment(std::vector<lit>& assumptions, size_t offset,
                   const std::vector<int>& vars, unsigned value) {
  for (size_t i = 0; i < vars.size(); ++i) {
    bool bit = (value >> (vars.size() - i - 1)) & 1U;
    assumptions[offset + i] = Abc_Var2Lit(vars[i], !bit);
  }
}

void PrintFlex(Abc_Ntk_t* network, const NodeIds& ands, const KlCut& cut) {
  std::unique_ptr<Aig_Man_t, decltype(&Aig_ManStop)> aig(
      Aig_ManStart(2 * Abc_NtkObjNumMax(network)), Aig_ManStop);
  std::vector<Aig_Obj_t*> original(Abc_NtkObjNumMax(network));
  auto forced = original;
  int constant = Abc_AigConst1(network)->Id;
  original[constant] = forced[constant] = Aig_ManConst1(aig.get());

  Abc_Obj_t* obj;
  int i;
  Abc_NtkForEachPi(network, obj, i) {
    original[obj->Id] = forced[obj->Id] = Aig_ObjCreateCi(aig.get());
  }
  for (int root : cut.roots) forced[root] = Aig_ObjCreateCi(aig.get());

  for (int id : ands) {
    obj = Abc_NtkObj(network, id);
    original[id] = Aig_And(aig.get(), Fanin(original, obj, false),
                           Fanin(original, obj, true));
    if (!forced[id]) {
      forced[id] = Aig_And(aig.get(), Fanin(forced, obj, false),
                            Fanin(forced, obj, true));
    }
  }

  Aig_Obj_t* differs = Aig_Not(Aig_ManConst1(aig.get()));
  Abc_NtkForEachPo(network, obj, i) {
    Aig_Obj_t* mismatch = Aig_Exor(aig.get(), Fanin(original, obj, false),
                                   Fanin(forced, obj, false));
    differs = Aig_Or(aig.get(), differs, mismatch);
  }
  Aig_ObjCreateCo(aig.get(), differs);
  for (int leaf : cut.leaves) Aig_ObjCreateCo(aig.get(), original[leaf]);
  Aig_ManCleanup(aig.get());

  std::unique_ptr<Cnf_Dat_t, decltype(&Cnf_DataFree)> cnf(
      Cnf_Derive(aig.get(), Aig_ManCoNum(aig.get())), Cnf_DataFree);
  std::unique_ptr<sat_solver, decltype(&sat_solver_delete)> solver(
      static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(cnf.get(), 1, 0)),
      sat_solver_delete);

  std::vector<int> leafVars, rootVars;
  for (size_t j = 0; j < cut.leaves.size(); ++j) {
    leafVars.push_back(cnf->pVarNums[Aig_ManCo(aig.get(), j + 1)->Id]);
  }
  for (size_t j = 0; j < cut.roots.size(); ++j) {
    int index = Abc_NtkPiNum(network) + j;
    rootVars.push_back(cnf->pVarNums[Aig_ManCi(aig.get(), index)->Id]);
  }
  std::vector<lit> assumptions(1 + leafVars.size() + rootVars.size());
  assumptions[0] = Abc_Var2Lit(cnf->pVarNums[Aig_ManCo(aig.get(), 0)->Id], 0);

  for (size_t j = 0; j < cut.roots.size(); ++j)
    printf("%s%d", j ? " " : "", cut.roots[j]);
  printf(":");
  for (int leaf : cut.leaves) printf(" %d", leaf);
  printf(":");

  // A counterexample is sufficient to forbid a root value. Unreachable leaf
  // assignments have no counterexamples, so their masks are naturally full.
  for (unsigned u = 0; u < (1U << leafVars.size()); ++u) {
    SetAssignment(assumptions, 1, leafVars, u);
    unsigned mask = 0;
    for (unsigned c = 0; c < (1U << rootVars.size()); ++c) {
      SetAssignment(assumptions, 1 + leafVars.size(), rootVars, c);
      if (!solver || sat_solver_solve(solver.get(), assumptions.data(),
                                      assumptions.data() + assumptions.size(),
                                      0, 0, 0, 0) == l_False) {
        mask |= 1U << c;
      }
    }
    printf(" %X", mask);
  }
  printf("\n");
}

bool ParseBound(const char* text, int max, int& value) {
  char* end;
  long number = std::strtol(text, &end, 10);
  if (end == text || *end || number < 1 || number > max) return false;
  value = static_cast<int>(number);
  return true;
}
}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  int k, l;
  if (argc != 3 || !ParseBound(argv[1], 6, k) || !ParseBound(argv[2], 4, l)) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l> (1 <= k <= 6, 1 <= l <= 4)\n");
    return 1;
  }

  Abc_Ntk_t* network = Abc_FrameReadNtk(frame);
  if (!network || !Abc_NtkIsStrash(network) || Abc_NtkLatchNum(network)) {
    Abc_Print(-1, "A strashed combinational network is required.\n");
    return 1;
  }

  NodeIds ands;
  Abc_Obj_t* node;
  int i;
  Vec_Ptr_t* ordered = Abc_NtkDfs(network, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, ordered, node, i) {
    if (Abc_AigNodeIsAnd(node)) ands.push_back(node->Id);
  }
  Vec_PtrFree(ordered);
  for (const auto& [roots, leaves] : KlCutSearch(network, ands, k, l).Run()) {
    PrintFlex(network, ands, {roots, leaves});
  }
  return 0;
}
