#include "lsvCut.h"

#include "base/abc/abc.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <iterator>
#include <limits>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

struct RootCut {
  int root;
  Lsv_Cut leaves;
  std::vector<int> nodes;
};

struct KlCut {
  std::vector<int> roots;
  Lsv_Cut leaves;
};

struct CutExit {
  int node = -1;
  int fanout = -1;
};

class KlCutSearch {
  using LeafIndex = std::map<Lsv_Cut, std::vector<std::size_t>>;

 public:
  KlCutSearch(Abc_Ntk_t* network, unsigned leaf_limit, unsigned root_limit)
      : network_(network),
        leaf_limit_(leaf_limit),
        root_limit_(root_limit),
        inside_(Abc_NtkObjNumMax(network)),
        chosen_root_(inside_.size()),
        blocked_(inside_.size()),
        visited_(inside_.size()),
        reaches_pi_(inside_.size()),
        by_covered_node_(inside_.size()),
        by_root_(inside_.size()) {}

  bool Run() {
    if (root_limit_ == 0) {
      return true;
    }
    std::vector<std::vector<Lsv_Cut>> single_root_cuts;
    if (!Lsv_EnumerateCuts(network_, leaf_limit_, single_root_cuts)) {
      return false;
    }
    Abc_Obj_t* node;
    int index;
    Abc_NtkForEachNode(network_, node, index) {
      const int id = Abc_ObjId(node);
      for (Lsv_Cut& leaves : single_root_cuts[id]) {
        // The first, trivial cut has the root itself as its only leaf.
        if (leaves.size() == 1 && leaves.front() == id) {
          continue;
        }
        std::vector<int> nodes = CollectNodes(node, leaves);
        if (!nodes.empty() && LeavesAreNecessary(leaves)) {
          candidates_.push_back({id, std::move(leaves), std::move(nodes)});
        }
      }
    }
    // Larger cones first give the search an early size bound.
    std::sort(candidates_.begin(), candidates_.end(),
              [](const RootCut& a, const RootCut& b) {
                return a.nodes.size() > b.nodes.size();
              });
    for (std::size_t i = 0; i < candidates_.size(); ++i) {
      const RootCut& candidate = candidates_[i];
      by_leaves_[candidate.leaves].push_back(i);
      // Index the boundary with each possible single new leaf omitted.
      Lsv_Cut shared = candidate.leaves;
      if (shared.empty()) {
        with_one_extra_leaf_[shared].push_back(i);
      }
      for (std::size_t j = 0; j < candidate.leaves.size(); ++j) {
        shared.erase(shared.begin() + j);
        with_one_extra_leaf_[shared].push_back(i);
        shared.insert(shared.begin() + j, candidate.leaves[j]);
      }
      by_root_[candidate.root].push_back(i);
      for (int id : candidate.nodes) {
        by_covered_node_[id].push_back(i);
      }
    }
    Extend(0, {}, {});
    return true;
  }

  const std::vector<KlCut>& MaximumCuts() const { return maximum_cuts_; }

 private:
  void StartVisit() {
    if (++generation_ == 0) {
      std::fill(visited_.begin(), visited_.end(), 0);
      ++generation_;
    }
  }

  // Record the cone above the leaves and discard candidates with unreached leaves.
  std::vector<int> CollectNodes(Abc_Obj_t* root, const Lsv_Cut& leaves) {
    StartVisit();
    for (int leaf : leaves) {
      blocked_[leaf] = true;
    }
    std::vector<int> nodes;
    std::size_t reached_leaves = 0;
    std::vector<Abc_Obj_t*> pending{root};
    while (!pending.empty()) {
      Abc_Obj_t* node = pending.back();
      pending.pop_back();
      const int id = Abc_ObjId(node);
      if (visited_[id] == generation_) {
        continue;
      }
      visited_[id] = generation_;
      if (blocked_[id]) {
        ++reached_leaves;
      } else if (Abc_ObjIsNode(node)) {
        nodes.push_back(id);
        pending.push_back(Abc_ObjFanin0(node));
        pending.push_back(Abc_ObjFanin1(node));
      }
    }
    for (int leaf : leaves) {
      blocked_[leaf] = false;
    }
    if (reached_leaves != leaves.size()) {
      return {};
    }
    std::sort(nodes.begin(), nodes.end());
    return nodes;
  }

  bool ReachesPi(Abc_Obj_t* node) {
    const int id = Abc_ObjId(node);
    if (blocked_[id]) {
      return false;
    }
    if (visited_[id] != generation_) {
      reaches_pi_[id] = Abc_ObjIsPi(node) ||
          (Abc_ObjIsNode(node) &&
           (ReachesPi(Abc_ObjFanin0(node)) || ReachesPi(Abc_ObjFanin1(node))));
      visited_[id] = generation_;
    }
    return reaches_pi_[id];
  }

  bool LeavesAreNecessary(const Lsv_Cut& leaves) {
    StartVisit();
    for (int leaf : leaves) {
      blocked_[leaf] = true;
    }
    // Each leaf is reachable from above. Check for a PI path below it
    // that avoids every other leaf. All queries share one memoized traversal.
    const bool minimal = std::all_of(leaves.begin(), leaves.end(), [&](int id) {
      Abc_Obj_t* leaf = Abc_NtkObj(network_, id);
      return Abc_ObjIsPi(leaf) || ReachesPi(Abc_ObjFanin0(leaf)) ||
             ReachesPi(Abc_ObjFanin1(leaf));
    });
    for (int leaf : leaves) {
      blocked_[leaf] = false;
    }
    return minimal;
  }

  bool BoundariesAgree(const RootCut& candidate, const Lsv_Cut& leaves) const {
    for (int leaf : candidate.leaves) {
      if (inside_[leaf]) {
        return false;
      }
    }
    for (int leaf : leaves) {
      if (std::binary_search(candidate.nodes.begin(), candidate.nodes.end(), leaf)) {
        return false;
      }
    }
    return true;
  }

  // With at most one free leaf, lookup by the subset of leaves already present.
  std::vector<std::size_t> CandidatesWithinBoundary(
      std::size_t start, const Lsv_Cut& leaves, const LeafIndex& index) const {
    std::vector<std::size_t> matches;
    Lsv_Cut subset;
    subset.reserve(leaves.size());
    const std::size_t subset_count = std::size_t{1} << leaves.size();
    for (std::size_t bits = 0; bits < subset_count; ++bits) {
      subset.clear();
      for (std::size_t i = 0; i < leaves.size(); ++i) {
        if ((bits >> i) & 1) {
          subset.push_back(leaves[i]);
        }
      }
      const auto bucket = index.find(subset);
      if (bucket != index.end()) {
        const auto& indices = bucket->second;
        const auto first = std::lower_bound(indices.begin(), indices.end(), start);
        matches.insert(matches.end(), first, indices.end());
      }
    }
    std::sort(matches.begin(), matches.end());
    matches.erase(std::unique(matches.begin(), matches.end()), matches.end());
    return matches;
  }

  // A final candidate must select the source as a root or include the fanout.
  std::vector<std::size_t> CandidatesRepairingExit(
      std::size_t start, CutExit exit) const {
    const auto& as_root = by_root_[exit.node];
    const auto& covers_fanout = by_covered_node_[exit.fanout];
    std::vector<std::size_t> matches;
    std::set_union(std::lower_bound(as_root.begin(), as_root.end(), start),
                   as_root.end(),
                   std::lower_bound(covers_fanout.begin(), covers_fanout.end(), start),
                   covers_fanout.end(), std::back_inserter(matches));
    return matches;
  }

  void Extend(std::size_t start, const Lsv_Cut& leaves, CutExit exit) {
    const std::size_t slots = root_limit_ - roots_.size();
    const bool repair_exit = slots == 1 && exit.node >= 0;
    const std::size_t free_leaves = leaf_limit_ - leaves.size();
    const bool use_leaf_index = !repair_exit && free_leaves <= 1 &&
        (std::size_t{1} << leaves.size()) < candidates_.size() - start;
    std::vector<std::size_t> matches;
    if (repair_exit) {
      matches = CandidatesRepairingExit(start, exit);
    } else if (use_leaf_index) {
      matches = CandidatesWithinBoundary(
          start, leaves, free_leaves == 0 ? by_leaves_ : with_one_extra_leaf_);
    }
    const bool indexed = repair_exit || use_leaf_index;
    const std::size_t count = indexed ? matches.size() : candidates_.size() - start;
    Lsv_Cut merged;
    merged.reserve(leaf_limit_);
    for (std::size_t pos = 0; pos < count; ++pos) {
      const std::size_t i = indexed ? matches[pos] : start + pos;
      const RootCut& candidate = candidates_[i];
      if (region_.size() + slots * candidate.nodes.size() < maximum_size_) {
        break;
      }
      if (chosen_root_[candidate.root] ||
          !Lsv_MergeCuts(leaves, candidate.leaves, leaf_limit_, merged) ||
          !BoundariesAgree(candidate, leaves) ||
          (merged != leaves && !LeavesAreNecessary(merged))) {
        continue;
      }

      const std::size_t old_size = region_.size();
      for (int id : candidate.nodes) {
        if (!inside_[id]) {
          inside_[id] = true;
          region_.push_back(id);
        }
      }
      roots_.push_back(candidate.root);
      chosen_root_[candidate.root] = true;

      // An interior node with a fanout that cannot enter the region must
      // become a root in any extension.
      CutExit open_exit;
      std::size_t required_roots = 0;
      for (int id : region_) {
        if (chosen_root_[id]) {
          continue;
        }
        Abc_Obj_t* node = Abc_NtkObj(network_, id);
        Abc_Obj_t* fanout;
        int fanout_index;
        Abc_ObjForEachFanout(node, fanout, fanout_index) {
          const int fanout_id = Abc_ObjId(fanout);
          if (!inside_[fanout_id]) {
            if (open_exit.node < 0) {
              open_exit = {id, fanout_id};
            }
            const auto& covers_fanout = by_covered_node_[fanout_id];
            if (covers_fanout.empty() || covers_fanout.back() <= i ||
                std::binary_search(merged.begin(), merged.end(), fanout_id)) {
              open_exit = {id, fanout_id};
              if (by_root_[id].empty() || by_root_[id].back() <= i) {
                required_roots = slots;
                break;
              }
              ++required_roots;
              break;
            }
          }
        }
        if (required_roots >= slots) {
          break;
        }
      }

      if (open_exit.node < 0 && region_.size() >= maximum_size_) {
        if (region_.size() > maximum_size_) {
          maximum_size_ = region_.size();
          maximum_cuts_.clear();
        }
        KlCut cut{roots_, merged};
        std::sort(cut.roots.begin(), cut.roots.end());
        maximum_cuts_.push_back(std::move(cut));
      }
      if (slots > 1 && required_roots < slots) {
        Extend(i + 1, merged, open_exit);
      }

      chosen_root_[candidate.root] = false;
      roots_.pop_back();
      while (region_.size() > old_size) {
        inside_[region_.back()] = false;
        region_.pop_back();
      }
    }
  }

  Abc_Ntk_t* network_;
  unsigned leaf_limit_;
  unsigned root_limit_;
  std::vector<bool> inside_;
  std::vector<bool> chosen_root_;
  std::vector<bool> blocked_;
  std::vector<unsigned> visited_;
  std::vector<bool> reaches_pi_;
  std::vector<std::vector<std::size_t>> by_covered_node_;
  std::vector<std::vector<std::size_t>> by_root_;
  unsigned generation_ = 0;
  std::vector<RootCut> candidates_;
  LeafIndex by_leaves_;
  LeafIndex with_one_extra_leaf_;
  std::vector<int> region_;
  std::vector<int> roots_;
  std::size_t maximum_size_ = 0;
  std::vector<KlCut> maximum_cuts_;
};

void SetAssignment(const std::vector<int>& variables, std::size_t value,
                   lit* assumptions) {
  for (std::size_t i = 0; i < variables.size(); ++i) {
    const bool bit = (value >> (variables.size() - i - 1)) & 1;
    assumptions[i] = Abc_Var2Lit(variables[i], !bit);
  }
}

class FlexibilityMiter {
 public:
  explicit FlexibilityMiter(Abc_Ntk_t* network, const KlCut& cut)
      : solver_(sat_solver_new(), sat_solver_delete) {
    std::vector<Abc_Obj_t*> affected;
    for (int root : cut.roots) {
      Abc_Obj_t* node = Abc_NtkObj(network, root);
      const int variable = sat_solver_addvar(Solver());
      forced_.emplace(node, variable);
      root_variables.push_back(variable);
      affected.push_back(node);
    }

    // Trace the root fanouts before encoding so both copies can share
    // every unaffected signal. Each driver is compared once even if it feeds
    // several POs.
    std::vector<Abc_Obj_t*> output_drivers;
    for (std::size_t i = 0; i < affected.size(); ++i) {
      Abc_Obj_t* node = affected[i];
      bool drives_output = false;
      Abc_Obj_t* fanout;
      int index;
      Abc_ObjForEachFanout(node, fanout, index) {
        if (Abc_ObjIsPo(fanout)) {
          drives_output = true;
        } else if (forced_.emplace(fanout, -1).second) {
          affected.push_back(fanout);
        }
      }
      if (drives_output) {
        output_drivers.push_back(node);
      }
    }
    if (output_drivers.empty()) {
      return;
    }

    std::vector<lit> differences;
    for (Abc_Obj_t* driver : output_drivers) {
      const int original = Encode(driver, false);
      const int forced = Encode(driver, true);
      const int differs = sat_solver_addvar(Solver());
      // A complemented PO inverts both copies, leaving the XOR unchanged.
      sat_solver_add_xor(Solver(), differs, original, forced, 0);
      differences.push_back(Abc_Var2Lit(differs, 0));
    }
    for (int leaf : cut.leaves) {
      leaf_variables.push_back(Encode(Abc_NtkObj(network, leaf), false));
    }
    // Every SAT query seeks a counterexample, so assert the miter output once.
    can_differ = sat_solver_addclause(Solver(), differences.data(),
                                     differences.data() + differences.size());
  }

  sat_solver* Solver() const { return solver_.get(); }

  std::vector<int> leaf_variables;
  std::vector<int> root_variables;
  bool can_differ = false;

 private:
  // Encode only the transitive fanins of the compared POs and the original
  // leaves. Forced root variables are preassigned and have no defining clauses.
  int Encode(Abc_Obj_t* node, bool force_roots) {
    const auto forced = forced_.find(node);
    int& variable = force_roots && forced != forced_.end()
                        ? forced->second
                        : original_.emplace(node, -1).first->second;
    if (variable >= 0) {
      return variable;
    }
    variable = sat_solver_addvar(Solver());
    if (Abc_ObjIsNode(node)) {
      const int a = Encode(Abc_ObjFanin0(node), force_roots);
      const int b = Encode(Abc_ObjFanin1(node), force_roots);
      sat_solver_add_and(Solver(), variable, a, b, Abc_ObjFaninC0(node),
                         Abc_ObjFaninC1(node), 0);
    } else if (Abc_AigNodeIsConst(node)) {
      lit constant = Abc_Var2Lit(variable, 0);
      sat_solver_addclause(Solver(), &constant, &constant + 1);
    }
    return variable;
  }

  std::unique_ptr<sat_solver, decltype(&sat_solver_delete)> solver_;
  std::unordered_map<Abc_Obj_t*, int> original_;
  std::unordered_map<Abc_Obj_t*, int> forced_;
};

std::vector<std::string> ComputeFlexibility(Abc_Ntk_t* network, const KlCut& cut) {
  const std::size_t row_count = std::size_t{1} << cut.leaves.size();
  const std::size_t root_values = std::size_t{1} << cut.roots.size();
  constexpr char hex[] = "0123456789ABCDEF";
  const std::string full_mask((root_values + 3) / 4,
                              hex[(1 << std::min<std::size_t>(root_values, 4)) - 1]);
  std::vector<std::string> masks(row_count, full_mask);

  FlexibilityMiter miter(network, cut);
  if (!miter.can_differ) {
    return masks;
  }
  std::vector<lit> assumptions(cut.leaves.size() + cut.roots.size());
  lit* const root_assumptions = assumptions.data() + cut.leaves.size();
  for (std::size_t u = 0; u < row_count; ++u) {
    SetAssignment(miter.leaf_variables, u, assumptions.data());
    if (sat_solver_solve(miter.Solver(), assumptions.data(), root_assumptions,
                         0, 0, 0, 0) == l_False) {
      continue;
    }
    std::vector<unsigned> digits(full_mask.size());
    for (std::size_t c = 0; c < root_values; ++c) {
      SetAssignment(miter.root_variables, c, root_assumptions);
      if (sat_solver_solve(miter.Solver(), assumptions.data(),
                           assumptions.data() + assumptions.size(),
                           0, 0, 0, 0) == l_False) {
        digits[digits.size() - 1 - c / 4] |= 1u << (c % 4);
      }
    }
    std::string& mask = masks[u];
    for (std::size_t digit = 0; digit < digits.size(); ++digit) {
      mask[digit] = hex[digits[digit]];
    }
    const auto first = mask.find_first_not_of('0');
    mask.erase(0, first == std::string::npos ? mask.size() - 1 : first);
  }
  return masks;
}

bool ParseLimit(const char* text, unsigned& limit) {
  char* end;
  errno = 0;
  const long value = std::strtol(text, &end, 10);
  if (errno || end == text || *end || value < 0 ||
      value >= std::numeric_limits<std::size_t>::digits) {
    return false;
  }
  limit = static_cast<unsigned>(value);
  return true;
}

void PrintIds(FILE* out, const std::vector<int>& ids) {
  for (std::size_t i = 0; i < ids.size(); ++i) {
    std::fprintf(out, "%s%d", i == 0 ? "" : " ", ids[i]);
  }
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  unsigned leaf_limit;
  unsigned root_limit;
  if (argc != 3 || !ParseLimit(argv[1], leaf_limit) ||
      !ParseLimit(argv[2], root_limit)) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    return 1;
  }
  Abc_Ntk_t* network = Abc_FrameReadNtk(frame);
  if (!network || !Abc_NtkIsStrash(network) || !Abc_NtkIsComb(network)) {
    Abc_Print(-1, "Requires a combinational AIG; run read and strash first.\n");
    return 1;
  }
  KlCutSearch search(network, leaf_limit, root_limit);
  if (!search.Run()) {
    Abc_Print(-1, "KL cut enumeration requires two-input AIG nodes.\n");
    return 1;
  }
  if (search.MaximumCuts().empty()) {
    return 0;
  }
  FILE* out = Abc_FrameReadOut(frame);
  for (const KlCut& cut : search.MaximumCuts()) {
    const auto masks = ComputeFlexibility(network, cut);
    PrintIds(out, cut.roots);
    std::fputs(": ", out);
    PrintIds(out, cut.leaves);
    std::fputc(':', out);
    for (const std::string& mask : masks) {
      std::fprintf(out, " %s", mask.c_str());
    }
    std::fputc('\n', out);
  }
  return 0;
}
