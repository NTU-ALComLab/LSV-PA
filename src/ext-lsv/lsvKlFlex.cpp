// Fall 2026 PA2. Developed with Codex assistance.
#include "lsvCut.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <map>
#include <memory>
#include <numeric>
#include <utility>
#include <vector>

namespace {

using Ids = std::vector<int>;
constexpr int kMaxRoots = 4;

bool Contains(const Ids& sorted, int id) {
  return std::binary_search(sorted.begin(), sorted.end(), id);
}

struct Cone {
  int root;
  Ids leaves;
  Ids nodes;  // Root and interior, sorted by ID.
};

struct Region {
  Ids leaves;
  Ids requiredRoots;  // Maximal nodes and nodes with an external fanout.
  Ids optionalRoots;  // Any interior node may also be named as a root.
};

// A valid cut is the union of cones at its maximal roots (those with no
// fanout inside the region). Each reached leaf of such a cone is essential:
// K3 supplies a path below the leaf avoiding every other leaf of the union.
// Thus it suffices to join minimal single-root cuts, even with nested roots.
class CutSearch {
 public:
  CutSearch(Abc_Ntk_t* network, int k, int l)
      : network_(network), k_(k), l_(l), inside_(Abc_NtkObjNumMax(network)),
        byRoot_(inside_.size()) {}

  bool Run() {
    if (lsv::EnumerateCuts(network_, k_, [this](Abc_Obj_t* node, const lsv::CutList& cuts) {
          order.push_back(node);
          CollectCones(Abc_ObjId(node), cuts);
          return true;
        })) return false;

    // Large cones first give an early lower bound on the winning size.
    ranked_.resize(cones_.size());
    std::iota(ranked_.begin(), ranked_.end(), 0);
    std::stable_sort(ranked_.begin(), ranked_.end(), [this](int a, int b) {
      return cones_[a].nodes.size() > cones_[b].nodes.size();
    });
    for (int rank = 0; rank < static_cast<int>(ranked_.size()); ++rank) {
      const Cone& cone = cones_[ranked_[rank]];
      byCount_[cone.leaves.size()].push_back(rank);
    }
    Search({}, 0);
    return true;
  }

  std::vector<Abc_Obj_t*> order;
  std::vector<Region> winners;

 private:
  void CollectCones(int root, const lsv::CutList& cuts) {
    std::vector<Ids> boundaries;
    for (const auto& cut : cuts) {
      if (cut.leafCount == 1 && cut.leaves[0] == root) continue;
      boundaries.emplace_back(cut.leaves, cut.leaves + cut.leafCount);
    }
    std::sort(boundaries.begin(), boundaries.end(), [](const Ids& a, const Ids& b) {
      return a.size() < b.size();
    });
    for (Ids& leaves : boundaries) {
      if (HasCutWithin(root, leaves)) continue;
      Ids nodes, pending{root};
      while (!pending.empty()) {
        int id = pending.back();
        pending.pop_back();
        if (inside_[id] || Contains(leaves, id)) continue;
        Abc_Obj_t* node = Abc_NtkObj(network_, id);
        if (Abc_AigNodeIsConst(node)) continue;
        inside_[id] = true;
        nodes.push_back(id);
        pending.push_back(Abc_ObjFaninId0(node));
        pending.push_back(Abc_ObjFaninId1(node));
      }
      for (int id : nodes) inside_[id] = false;
      std::sort(nodes.begin(), nodes.end());
      byRoot_[root].push_back(cones_.size());
      cones_.push_back({root, std::move(leaves), std::move(nodes)});
    }
  }

  bool HasCutWithin(int root, const Ids& leaves) const {
    for (int index : byRoot_[root]) {
      const Ids& cut = cones_[index].leaves;
      if (cut.size() > leaves.size()) break;  // Stored by increasing size.
      if (std::includes(leaves.begin(), leaves.end(), cut.begin(), cut.end())) return true;
    }
    return false;
  }

  void Record(const Ids& leaves) {
    if (body_.size() < best_) return;
    Ids required, optional;
    for (int id : body_) {
      bool exposed = std::find(tops_.begin(), tops_.end(), id) != tops_.end();
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(network_, id), fanout, i) {
        if (!inside_[Abc_ObjId(fanout)]) {
          exposed = true;
          break;
        }
      }
      (exposed ? required : optional).push_back(id);
      if (required.size() > static_cast<size_t>(l_)) return;
    }
    if (body_.size() > best_) {
      best_ = body_.size();
      winners.clear();
    }
    winners.push_back({leaves, std::move(required), std::move(optional)});
  }

  void Join(const Cone& cone, const Ids& leaves, int next) {
    // Stop at exactly the same leaves after joining. Top roots must remain
    // incomparable within the region; nested roots are added at output time.
    if (inside_[cone.root]) return;
    for (int top : tops_) if (Contains(cone.nodes, top)) return;
    for (int leaf : cone.leaves) if (inside_[leaf]) return;
    for (int leaf : leaves) if (Contains(cone.nodes, leaf)) return;

    Ids merged;
    std::set_union(leaves.begin(), leaves.end(), cone.leaves.begin(), cone.leaves.end(),
                   std::back_inserter(merged));
    if (merged.size() > static_cast<size_t>(k_)) return;
    // Every leaf is reached. It also needs a continuation to some PI that
    // avoids the other leaves (K3). A cut below it would block all such paths.
    if (!tops_.empty() && merged != leaves && merged != cone.leaves) {
      for (int leaf : merged) if (HasCutWithin(leaf, merged)) return;
    }

    size_t before = body_.size();
    for (int id : cone.nodes) {
      if (inside_[id]) continue;
      inside_[id] = true;
      body_.push_back(id);
    }
    tops_.push_back(cone.root);
    Record(merged);
    size_t remaining = l_ - tops_.size();
    if (remaining && body_.size() + remaining * cone.nodes.size() >= best_)
      Search(merged, next);
    tops_.pop_back();
    while (body_.size() > before) {
      inside_[body_.back()] = false;
      body_.pop_back();
    }
  }

  // Enumerate fixed-cardinality subsets of at most six leaves.
  template<class Visit>
  static void Subsets(const Ids& leaves, int count, Visit visit) {
    Ids subset;
    subset.reserve(count);
    auto choose = [&](auto& self, size_t first) -> void {
      if (static_cast<int>(subset.size()) == count) {
        visit(subset);
        return;
      }
      size_t needed = count - subset.size();
      for (size_t i = first; i + needed <= leaves.size(); ++i) {
        subset.push_back(leaves[i]);
        self(self, i + 1);
        subset.pop_back();
      }
    };
    choose(choose, 0);
  }

  // A cone with s leaves must share at least s - freeLeaves boundary IDs.
  // Build only the overlap indexes actually used during this search.
  using Index = std::map<Ids, Ids>;
  const Index& OverlapIndex(int count, int shared) {
    Index& index = overlaps_[count][shared];
    if (index.empty())
      for (int rank : byCount_[count])
        Subsets(cones_[ranked_[rank]].leaves, shared,
                [&](const Ids& key) { index[key].push_back(rank); });
    return index;
  }

  void Search(const Ids& leaves, int first) {
    const int freeLeaves = k_ - static_cast<int>(leaves.size());
    const size_t freeRoots = l_ - tops_.size();
    auto scan = [&](const Ids& ranks, const Ids& key) {
      for (auto it = std::lower_bound(ranks.begin(), ranks.end(), first); it != ranks.end(); ++it) {
        const Cone& cone = cones_[ranked_[*it]];
        // Even disjoint cones no larger than this one cannot beat this bound.
        if (body_.size() + freeRoots * cone.nodes.size() < best_) break;
        if (!key.empty() && key.size() < cone.leaves.size()) {
          // A cone can match several keys. Use its first shared IDs only.
          size_t j = 0;
          for (int leaf : leaves) {
            if (!Contains(cone.leaves, leaf)) continue;
            if (key[j] != leaf) break;
            if (++j == key.size()) break;
          }
          if (j < key.size()) continue;
        }
        Join(cone, leaves, *it + 1);
      }
    };
    for (int count = 0; count <= k_; ++count) {
      const Ids& ranks = byCount_[count];
      if (ranks.empty() || ranks.back() < first) continue;
      if (body_.size() + freeRoots * cones_[ranked_[ranks.front()]].nodes.size() < best_) continue;
      if (count <= freeLeaves) {
        scan(ranks, {});
      } else {
        int shared = count - freeLeaves;
        const Index& index = OverlapIndex(count, shared);
        Subsets(leaves, shared, [&](const Ids& key) {
          auto found = index.find(key);
          if (found != index.end()) scan(found->second, key);
        });
      }
    }
  }

  Abc_Ntk_t* network_;
  int k_, l_;
  std::vector<char> inside_;
  std::vector<Cone> cones_;
  std::vector<Ids> byRoot_;
  Ids byCount_[lsv::kMaxCutLeaves + 1];
  Index overlaps_[lsv::kMaxCutLeaves + 1][lsv::kMaxCutLeaves + 1];
  Ids ranked_, tops_, body_;
  size_t best_ = 0;
};

// Encode both circuits directly in ABC's incremental SAT solver. Original
// object IDs are SAT variables; the forced copy shares everything outside
// the transitive fanout of the roots.
bool PrintFlex(Abc_Ntk_t* network, const std::vector<Abc_Obj_t*>& order,
               const Ids& leaves, Ids roots) {
  std::sort(roots.begin(), roots.end());
  std::unique_ptr<sat_solver, decltype(&sat_solver_delete)> solver(sat_solver_new(), sat_solver_delete);
  sat_solver* sat = solver.get();
  int objects = Abc_NtkObjNumMax(network);
  sat_solver_setnvars(sat, objects);
  sat_solver_add_const(sat, Abc_ObjId(Abc_AigConst1(network)), 0);
  Ids forced(objects);
  std::iota(forced.begin(), forced.end(), 0);
  for (int root : roots) forced[root] = sat_solver_addvar(sat);
  for (Abc_Obj_t* node : order) {
    int id = Abc_ObjId(node), a = Abc_ObjFaninId0(node), b = Abc_ObjFaninId1(node);
    int invA = Abc_ObjFaninC0(node), invB = Abc_ObjFaninC1(node);
    sat_solver_add_and(sat, id, a, b, invA, invB, 0);
    if (forced[id] == id && (forced[a] != a || forced[b] != b)) {
      forced[id] = sat_solver_addvar(sat);
      sat_solver_add_and(sat, forced[id], forced[a], forced[b], invA, invB, 0);
    }
  }
  std::vector<lit> differences;
  Abc_Obj_t* po;
  int i;
  Abc_NtkForEachPo(network, po, i) {
    int id = Abc_ObjFaninId0(po);
    if (forced[id] == id) continue;
    int diff = sat_solver_addvar(sat);
    // A PO complement is the same in both copies and cancels in the XOR.
    sat_solver_add_xor(sat, diff, id, forced[id], 0);
    differences.push_back(toLit(diff));
  }
  const int rootValues = 1 << roots.size();
  const unsigned allAllowed = (1u << rootValues) - 1;
  std::vector<unsigned> masks(1u << leaves.size(), allAllowed);
  if (!differences.empty() && sat_solver_addclause(sat, differences.data(),
                                                   differences.data() + differences.size())) {
    std::vector<lit> assumptions(leaves.size() + roots.size());
    for (unsigned u = 0; u < masks.size(); ++u) {
      for (size_t j = 0; j < leaves.size(); ++j)
        assumptions[j] = toLitCond(leaves[j], !((u >> (leaves.size() - 1 - j)) & 1));
      for (int c = 0; c < rootValues; ++c) {
        for (size_t j = 0; j < roots.size(); ++j)
          assumptions[leaves.size() + j] =
              toLitCond(forced[roots[j]], !((c >> (roots.size() - 1 - j)) & 1));
        int result = sat_solver_solve(sat, assumptions.data(),
                                      assumptions.data() + assumptions.size(), 0, 0, 0, 0);
        if (result == l_Undef) {
          Abc_Print(-1, "SAT solver could not determine cut flexibility.\n");
          return false;
        }
        if (result == l_True) masks[u] &= ~(1u << c);
      }
    }
  }
  for (size_t j = 0; j < roots.size(); ++j) std::printf("%s%d", j ? " " : "", roots[j]);
  std::printf(":");
  for (int leaf : leaves) std::printf(" %d", leaf);
  std::printf(":");
  for (unsigned mask : masks) std::printf(" %X", mask);
  std::printf("\n");
  return true;
}

bool PrintRootSets(Abc_Ntk_t* network, const std::vector<Abc_Obj_t*>& order,
                   const Region& region, Ids& roots, size_t first, int limit) {
  if (!PrintFlex(network, order, region.leaves, roots)) return false;
  if (static_cast<int>(roots.size()) == limit) return true;
  for (size_t i = first; i < region.optionalRoots.size(); ++i) {
    roots.push_back(region.optionalRoots[i]);
    if (!PrintRootSets(network, order, region, roots, i + 1, limit)) return false;
    roots.pop_back();
  }
  return true;
}

int ReadBound(const char* argument, int maximum) {
  char* end;
  long value = std::strtol(argument, &end, 10);
  return end != argument && !*end && value >= 1 && value <= maximum ? static_cast<int>(value) : 0;
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  int k = argc == 3 ? ReadBound(argv[1], lsv::kMaxCutLeaves) : 0;
  int l = argc == 3 ? ReadBound(argv[2], kMaxRoots) : 0;
  if (!k || !l) {
    Abc_Print(-2, "usage: lsv_kl_flex <k: 1..6> <l: 1..4>\n");
    return 1;
  }
  Abc_Ntk_t* network = Abc_FrameReadNtk(frame);
  if (!network || !Abc_NtkIsStrash(network) || !Abc_NtkIsComb(network)) {
    Abc_Print(-1, "lsv_kl_flex requires a combinational AIG. Read a circuit and run strash first.\n");
    return 1;
  }
  CutSearch search(network, k, l);
  if (!search.Run()) return 1;
  for (const Region& region : search.winners) {
    Ids roots = region.requiredRoots;
    if (!PrintRootSets(network, search.order, region, roots, 0, l)) return 1;
  }
  return 0;
}
