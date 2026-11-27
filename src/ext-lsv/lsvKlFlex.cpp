// Fall 2026 PA2. Developed with Codex assistance.
#include "lsvCut.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <iterator>
#include <memory>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

namespace {

using Ids = std::vector<int>;
constexpr int kMaxRoots = 4;

bool Contains(const Ids& sorted, int id) {
  return std::binary_search(sorted.begin(), sorted.end(), id);
}

uint64_t Signature(const Ids& ids) {
  uint64_t bits = 0;
  for (int id : ids) bits |= uint64_t(1) << (id % 64);
  return bits;
}

struct Cone {
  int root;
  uint64_t signature;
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
        byRoot_(inside_.size()), covered_(inside_.size()) {}

  bool Run() {
    if (lsv::EnumerateCuts(network_, k_, [this](Abc_Obj_t* node, lsv::CutList& cuts) {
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
    for (auto& lists : byLeaf_) lists.resize(inside_.size());
    rankOf_.resize(ranked_.size());
    for (int rank = 0; rank < static_cast<int>(ranked_.size()); ++rank) {
      rankOf_[ranked_[rank]] = rank;
      const Cone& cone = cones_[ranked_[rank]];
      byCount_[cone.leaves.size()].push_back(rank);
      for (int leaf : cone.leaves) byLeaf_[cone.leaves.size()][leaf].push_back(rank);
    }
    // Seed a safe lower bound before exploring combinations on large graphs.
    for (int index : ranked_) {
      const Cone& cone = cones_[index];
      int required = 0;
      for (int id : cone.nodes) {
        Abc_Obj_t* fanout;
        int i;
        bool exposed = id == cone.root;
        Abc_ObjForEachFanout(Abc_NtkObj(network_, id), fanout, i)
          if (!Contains(cone.nodes, Abc_ObjId(fanout))) { exposed = true; break; }
        if (exposed && ++required > l_) break;
      }
      if (required <= l_) { best_ = cone.nodes.size(); break; }
    }
    for (size_t rank = 0; rank < ranked_.size(); ++rank) {
      const Cone& cone = cones_[ranked_[rank]];
      if (cone.nodes.size() * l_ < best_) break;
      Join(cone, {}, rank + 1, nullptr);
    }
    return true;
  }

  std::vector<Abc_Obj_t*> order;
  std::vector<Region> winners;

 private:
  void CollectCones(int root, lsv::CutList& cuts) {
    // Every minimum-by-inclusion parent cut is a union of minimum child
    // cuts: shrinking the child cuts can only shrink their union.
    std::sort(cuts.begin(), cuts.end(), [](const lsv::LsvCut& a, const lsv::LsvCut& b) {
      return a.leafCount < b.leafCount;
    });
    size_t kept = 0;
    for (const auto& cut : cuts) {
      if (cut.leafCount == 1 && cut.leaves[0] == root) {
        cuts[kept++] = cut;
        continue;
      }
      Ids leaves(cut.leaves, cut.leaves + cut.leafCount);
      uint64_t signature = Signature(leaves);
      if (HasCutWithin(root, leaves, signature)) continue;
      cuts[kept++] = cut;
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
      cones_.push_back({root, signature, std::move(leaves), std::move(nodes)});
    }
    cuts.resize(kept);
  }

  bool HasCutWithin(int root, const Ids& leaves, uint64_t signature) const {
    for (int index : byRoot_[root]) {
      const Ids& cut = cones_[index].leaves;
      if (cut.size() > leaves.size()) break;  // Stored by increasing size.
      if ((cones_[index].signature & ~signature) == 0 &&
          std::includes(leaves.begin(), leaves.end(), cut.begin(), cut.end())) return true;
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

  // An escaping fanout can become internal only if one of its cuts fits
  // the final leaf budget and uses no current body node as a leaf.
  bool CanCover(int fanout, const Ids& leaves, uint64_t signature) const {
    if (Contains(leaves, fanout)) return false;
    for (int index : byRoot_[fanout]) {
      const Cone& cone = cones_[index];
      if (__builtin_popcountll(signature | cone.signature) > k_) continue;
      size_t count = leaves.size();
      bool fits = true;
      for (int leaf : cone.leaves) {
        if (inside_[leaf] || (!Contains(leaves, leaf) && ++count > static_cast<size_t>(k_))) {
          fits = false;
          break;
        }
      }
      if (fits) return true;
    }
    return false;
  }

  int RemainingTops(const Ids& leaves) const {
    int remaining = l_ - static_cast<int>(tops_.size());
    const uint64_t signature = Signature(leaves);
    for (int id : body_) {
      if (std::find(tops_.begin(), tops_.end(), id) != tops_.end()) continue;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(network_, id), fanout, i) {
        int other = Abc_ObjId(fanout);
        if (!inside_[other] && !CanCover(other, leaves, signature)) {
          if (--remaining == 0) return 0;
          break;
        }
      }
    }
    return remaining;
  }

  void Join(const Cone& cone, const Ids& leaves, int next, const Ids* fixedRanks) {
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
      uint64_t signature = Signature(merged);
      for (int leaf : merged) if (HasCutWithin(leaf, merged, signature)) return;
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
      remaining = RemainingTops(merged);
    if (remaining && body_.size() + remaining * cone.nodes.size() >= best_) {
      if (fixedRanks) ScanFixed(merged, next, *fixedRanks, remaining);
      else if (static_cast<int>(merged.size()) == k_) SearchFixed(merged, next, remaining);
      else Search(merged, next, remaining);
    }
    tops_.pop_back();
    while (body_.size() > before) {
      inside_[body_.back()] = false;
      body_.pop_back();
    }
  }

  void ScanFixed(const Ids& leaves, int first, const Ids& ranks, size_t remaining) {
    for (auto it = std::lower_bound(ranks.begin(), ranks.end(), first); it != ranks.end(); ++it) {
      const Cone& cone = cones_[ranked_[*it]];
      if (body_.size() + remaining * cone.nodes.size() < best_) break;
      Join(cone, leaves, *it + 1, &ranks);
    }
  }

  // With all k leaves committed, forward propagation gives a bound on the
  // entire region and a local list of every root a completion could add.
  void SearchFixed(const Ids& leaves, int first, size_t remaining) {
    Ids queue = leaves;
    for (int id : queue) covered_[id] = true;
    int constant = Abc_ObjId(Abc_AigConst1(network_));
    covered_[constant] = true;
    queue.push_back(constant);
    size_t seeds = queue.size();
    for (size_t i = 0; i < queue.size(); ++i) {
      Abc_Obj_t* fanout;
      int j;
      Abc_ObjForEachFanout(Abc_NtkObj(network_, queue[i]), fanout, j) {
        int id = Abc_ObjId(fanout);
        if (covered_[id] || !Abc_ObjIsNode(fanout)) continue;
        if (covered_[Abc_ObjFaninId0(fanout)] && covered_[Abc_ObjFaninId1(fanout)]) {
          covered_[id] = true;
          queue.push_back(id);
        }
      }
    }
    for (int id : queue) covered_[id] = false;
    if (queue.size() - seeds < best_) return;
    Ids ranks;
    for (size_t i = seeds; i < queue.size(); ++i) {
      int root = queue[i];
      if (inside_[root]) continue;
      for (int index : byRoot_[root]) {
        const Cone& cone = cones_[index];
        if (rankOf_[index] >= first &&
            std::includes(leaves.begin(), leaves.end(), cone.leaves.begin(), cone.leaves.end()))
          ranks.push_back(rankOf_[index]);
      }
    }
    std::sort(ranks.begin(), ranks.end());
    ScanFixed(leaves, first, ranks, remaining);
  }

  void Search(const Ids& leaves, int first, size_t freeRoots) {
    const int freeLeaves = k_ - static_cast<int>(leaves.size());
    const uint64_t signature = Signature(leaves);
    auto scan = [&](const Ids& ranks, const Ids& anchors, size_t anchor) {
      for (auto it = std::lower_bound(ranks.begin(), ranks.end(), first); it != ranks.end(); ++it) {
        const Cone& cone = cones_[ranked_[*it]];
        if (body_.size() + freeRoots * cone.nodes.size() < best_) break;
        // Collisions only underestimate union size. Join checks actual IDs.
        if (__builtin_popcountll(signature | cone.signature) > k_) continue;
        auto earlier = std::find_if(anchors.begin(), anchors.begin() + anchor,
                                    [&](int leaf) { return Contains(cone.leaves, leaf); });
        if (earlier == anchors.begin() + anchor) Join(cone, leaves, *it + 1, nullptr);
      }
    };
    for (int count = 0; count <= k_; ++count) {
      const Ids& ranks = byCount_[count];
      if (ranks.empty() || ranks.back() < first) continue;
      if (body_.size() + freeRoots * cones_[ranked_[ranks.front()]].nodes.size() < best_) continue;
      if (count <= freeLeaves) {
        scan(ranks, {}, 0);
        continue;
      }
      // At least (count - freeLeaves) IDs must be shared. Even after
      // omitting one fewer than that many IDs, a match needs an anchor.
      // Omit the longest posting lists and visit each match at its first anchor.
      Ids anchors = leaves;
      const auto& lists = byLeaf_[count];
      std::sort(anchors.begin(), anchors.end(), [&](int a, int b) {
        return lists[a].size() < lists[b].size();
      });
      anchors.resize(anchors.size() - (count - freeLeaves - 1));
      for (size_t i = 0; i < anchors.size(); ++i) scan(lists[anchors[i]], anchors, i);
    }
  }

  Abc_Ntk_t* network_;
  int k_, l_;
  std::vector<char> inside_;
  std::vector<Cone> cones_;
  std::vector<Ids> byRoot_;
  Ids byCount_[lsv::kMaxCutLeaves + 1];
  std::vector<Ids> byLeaf_[lsv::kMaxCutLeaves + 1];
  std::vector<char> covered_;
  Ids ranked_, rankOf_, tops_, body_;
  size_t best_ = 0;
};

// Concrete PI patterns can disprove many (leaf value, forced root value)
// pairs at once. Every surviving non-nominal pair still goes to SAT.
void RemoveSimulatedMismatches(Abc_Ntk_t* network, const std::vector<Abc_Obj_t*>& order,
                               const Ids& leaves, const Ids& roots, std::vector<unsigned>& masks) {
  std::vector<uint64_t> original(Abc_NtkObjNumMax(network)), forced(original.size());
  std::vector<int> rootBit(original.size(), -1);
  for (size_t j = 0; j < roots.size(); ++j) rootBit[roots[j]] = roots.size() - 1 - j;
  auto evaluate = [](const std::vector<uint64_t>& value, Abc_Obj_t* node) {
    uint64_t a = value[Abc_ObjFaninId0(node)], b = value[Abc_ObjFaninId1(node)];
    return (Abc_ObjFaninC0(node) ? ~a : a) & (Abc_ObjFaninC1(node) ? ~b : b);
  };
  std::mt19937_64 random(20261127);
  original[Abc_ObjId(Abc_AigConst1(network))] = ~uint64_t(0);
  for (int batch = 0; batch < 8; ++batch) {
    Abc_Obj_t* port;
    int i;
    Abc_NtkForEachPi(network, port, i) original[Abc_ObjId(port)] = random();
    for (Abc_Obj_t* node : order) original[Abc_ObjId(node)] = evaluate(original, node);
    int rows[64] = {};
    for (int leaf : leaves)
      for (int lane = 0; lane < 64; ++lane)
        rows[lane] = 2 * rows[lane] + ((original[leaf] >> lane) & 1);
    forced = original;
    for (int c = 0; c < (1 << roots.size()); ++c) {
      for (Abc_Obj_t* node : order) {
        int id = Abc_ObjId(node);
        if (rootBit[id] < 0) forced[id] = evaluate(forced, node);
        else forced[id] = ((c >> rootBit[id]) & 1) ? ~uint64_t(0) : 0;
      }
      uint64_t mismatch = 0;
      Abc_NtkForEachPo(network, port, i) {
        int driver = Abc_ObjFaninId0(port);
        mismatch |= original[driver] ^ forced[driver];
      }
      while (mismatch) {
        int lane = __builtin_ctzll(mismatch);
        masks[rows[lane]] &= ~(1u << c);
        mismatch &= mismatch - 1;
      }
    }
  }
}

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
    lsv::LsvCut cut;
    cut.leafCount = leaves.size();
    std::copy(leaves.begin(), leaves.end(), cut.leaves);
    std::vector<uint64_t> truth(roots.size());
    for (size_t j = 0; j < roots.size(); ++j)
      if (!lsv::EvaluateTruthTable(Abc_NtkObj(network, roots[j]), cut, truth[j])) return false;
    RemoveSimulatedMismatches(network, order, leaves, roots, masks);
    std::vector<lit> assumptions(leaves.size() + roots.size());
    for (unsigned u = 0; u < masks.size(); ++u) {
      int nominal = 0;
      for (uint64_t table : truth) nominal = 2 * nominal + ((table >> u) & 1);
      for (size_t j = 0; j < leaves.size(); ++j)
        assumptions[j] = toLitCond(leaves[j], !((u >> (leaves.size() - 1 - j)) & 1));
      for (int c = 0; c < rootValues; ++c) {
        if (c == nominal || !(masks[u] & (1u << c))) continue;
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
