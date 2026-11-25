#include "lsvCuts.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

#include <array>
#include <cstdlib>
#include <iterator>
#include <map>
#include <set>

namespace {
using Ids = Lsv_Cut;
using Winners = std::map<Ids, std::set<Ids>>;

bool contains(const Ids& ids, int id) {
  return std::binary_search(ids.begin(), ids.end(), id);
}

Ids subset(const Ids& ids, unsigned mask) {
  Ids selected;
  for (size_t i = 0; i < ids.size(); ++i)
    if ((mask >> i) & 1) selected.push_back(ids[i]);
  return selected;
}

struct Candidate {
  int root;
  Ids leaves;
  int size;
};

class Search {
 public:
  Search(Abc_Ntk_t* network, int k, int l) : ntk(network), k(k), l(l) {
    std::vector<Lsv_CutSet> cuts;
    Lsv_NtkEnumerateCuts(ntk, k, cuts);
    Abc_Obj_t* obj;
    int i;
    Abc_NtkForEachNode(ntk, obj, i) {
      for (const auto& leaves : cuts[obj->Id]) {
        if (contains(leaves, obj->Id)) continue;
        collect({obj->Id}, leaves);
        if (canCoverFanouts({obj->Id}))
          choices.push_back({obj->Id, leaves, int(area.size())});
      }
    }
    std::sort(choices.begin(), choices.end(), [](const Candidate& a, const Candidate& b) {
      return a.size > b.size;
    });
    for (int pos = 0; pos < int(choices.size()); ++pos) {
      const auto& leaves = choices[pos].leaves;
      for (unsigned mask = 0; mask < (1u << leaves.size()); ++mask)
        index[leaves.size()][subset(leaves, mask)].push_back(pos);
    }
  }

  Winners run() {
    extend(0, {}, {}, 0);
    return std::move(winners);
  }

 private:
  Abc_Ntk_t* ntk;
  int k, l, best = 0;
  std::vector<Candidate> choices;
  std::array<std::map<Ids, Ids>, 7> index;
  Winners winners;
  Ids area, stack;

  // Mark precisely the ANDs above the cut boundary.
  void collect(const Ids& roots, const Ids& leaves) {
    Abc_NtkIncrementTravId(ntk);
    area.clear();
    stack = roots;
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      Abc_Obj_t* node = Abc_NtkObj(ntk, id);
      if (contains(leaves, id) || Abc_NodeIsTravIdCurrent(node) || !Abc_ObjIsNode(node)) continue;
      Abc_NodeSetTravIdCurrent(node);
      area.push_back(id);
      stack.push_back(Abc_ObjFaninId0(node));
      stack.push_back(Abc_ObjFaninId1(node));
    }
  }

  // In a minimal KL cut each leaf has a path below it avoiding all other
  // leaves. Thus the first leaves reached from any single root form one of
  // its minimal cuts, and that single-root area is wholly inside the KL cut.
  // Every path from this area to a PO needs a root before it can escape.
  // Paths that avoid all selected roots lower-bound the extra roots needed.
  bool canCoverFanouts(const Ids& roots) {
    int paths = 0;
    for (int source : area) {
      if (contains(roots, source)) continue;
      stack.clear();
      stack.push_back(source);
      while (!stack.empty()) {
        auto* node = Abc_NtkObj(ntk, stack.back());
        stack.pop_back();
        if (Abc_ObjIsPo(node)) {
          if (++paths + int(roots.size()) > l) return false;
          break;
        }
        Abc_Obj_t* fanout;
        int i;
        Abc_ObjForEachFanout(node, fanout, i) {
          // collect() already marked the area. A successful path starts at
          // source and stays outside it. Keep marks across searches so the
          // paths found for different sources are vertex-disjoint.
          if (Abc_NodeIsTravIdCurrent(fanout)) continue;
          Abc_NodeSetTravIdCurrent(fanout);
          stack.push_back(fanout->Id);
        }
      }
    }
    return true;
  }

  bool opensPath(const Ids& roots, const Ids& leaves, int removed) {
    Abc_NtkIncrementTravId(ntk);
    stack = roots;
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      Abc_Obj_t* node = Abc_NtkObj(ntk, id);
      if ((id != removed && contains(leaves, id)) || Abc_NodeIsTravIdCurrent(node)) continue;
      if (Abc_ObjIsPi(node)) return true;
      if (!Abc_ObjIsNode(node)) continue;
      Abc_NodeSetTravIdCurrent(node);
      stack.push_back(Abc_ObjFaninId0(node));
      stack.push_back(Abc_ObjFaninId1(node));
    }
    return false;
  }

  bool fanoutFree(const Ids& roots) {
    for (int id : area) {
      if (contains(roots, id)) continue;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i)
        if (!Abc_NodeIsTravIdCurrent(fanout)) return false;
    }
    return true;
  }

  void consider(const Ids& roots, const Ids& leaves) {
    const int size = int(area.size());
    for (int id : leaves)
      if (!opensPath(roots, leaves, id)) return;
    if (size > best) winners.clear();
    best = size;
    winners[roots].insert(leaves);
  }

  // For a minimal multi-root cut, choose a minimal subset covering each
  // individual root. Their union must be the full boundary by K3.
  void extend(int start, const Ids& roots, const Ids& leaves, int upper) {
    const int slots = l - int(roots.size());
    if (!slots || start == int(choices.size()) ||
        upper + slots * static_cast<long long>(choices[start].size) < best) return;
    const int room = k - int(leaves.size());
    for (unsigned mask = 0; mask < (1u << leaves.size()); ++mask) {
      Ids shared = subset(leaves, mask);
      for (int n = 0; n <= k; ++n) {
        // A choice of n leaves must share at least n-room existing leaves.
        if (int(shared.size()) != std::max(0, n - room)) continue;
        auto bucket = index[n].find(shared);
        if (bucket == index[n].end()) continue;
        const auto& list = bucket->second;
        for (auto it = std::lower_bound(list.begin(), list.end(), start); it != list.end(); ++it) {
          const auto& choice = choices[*it];
          if (upper + slots * static_cast<long long>(choice.size) < best) break;
          if (contains(roots, choice.root) || contains(leaves, choice.root)) continue;
          if (!shared.empty()) {
            Ids common;
            std::set_intersection(leaves.begin(), leaves.end(), choice.leaves.begin(),
                                  choice.leaves.end(), std::back_inserter(common));
            // Visit only the bucket for the first required shared IDs.
            if (!std::equal(shared.begin(), shared.end(), common.begin())) continue;
          }
          if (std::any_of(roots.begin(), roots.end(), [&](int r) { return contains(choice.leaves, r); }))
            continue;
          Ids nextLeaves, nextRoots = roots;
          Lsv_CutMerge(leaves, choice.leaves, k, nextLeaves);
          nextRoots.insert(std::lower_bound(nextRoots.begin(), nextRoots.end(), choice.root), choice.root);
          collect(nextRoots, nextLeaves);
          int size = int(area.size());
          if (size + (slots - 1LL) * choice.size < best) continue;
          if (fanoutFree(nextRoots)) {
            if (size >= best) consider(nextRoots, nextLeaves);
          } else if (slots == 1 || !canCoverFanouts(nextRoots)) {
            continue;
          }
          extend(*it + 1, nextRoots, nextLeaves, size);
        }
      }
    }
  }
};

// Use original object IDs as SAT variables. Only ANDs downstream of a
// forced root need fresh variables in the second copy of the network.
class Miter {
 public:
  Miter(Abc_Ntk_t* ntk, const Ids& roots)
      : sat(sat_solver_new()), forced(Abc_NtkObjNumMax(ntk)) {
    sat_solver_setnvars(sat, int(forced.size()));
    for (int i = 0; i < int(forced.size()); ++i) forced[i] = i;
    lit one = toLit(Abc_AigConst1(ntk)->Id);
    sat_solver_addclause(sat, &one, &one + 1);
    for (int r : roots) forced[r] = sat_solver_addvar(sat);
    Vec_Ptr_t* order = Abc_NtkDfs(ntk, 1);
    Abc_Obj_t* node;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t*, order, node, i) {
      int id = node->Id, a = Abc_ObjFaninId0(node), b = Abc_ObjFaninId1(node);
      int ca = Abc_ObjFaninC0(node), cb = Abc_ObjFaninC1(node);
      sat_solver_add_and(sat, id, a, b, ca, cb, 0);
      if (forced[id] != id || (forced[a] == a && forced[b] == b)) continue;
      forced[id] = sat_solver_addvar(sat);
      sat_solver_add_and(sat, forced[id], forced[a], forced[b], ca, cb, 0);
    }
    Vec_PtrFree(order);
    Ids differences;
    Abc_NtkForEachPo(ntk, node, i) {
      int id = Abc_ObjFaninId0(node);
      if (id == forced[id]) continue;
      int diff = sat_solver_addvar(sat);
      sat_solver_add_xor(sat, diff, id, forced[id], 0);
      differences.push_back(toLit(diff));
    }
    observable = !differences.empty() &&
        sat_solver_addclause(sat, differences.data(), differences.data() + differences.size());
  }

  ~Miter() { sat_solver_delete(sat); }

  void print(const Ids& roots, const Ids& leaves) {
    for (size_t i = 0; i < roots.size(); ++i) Abc_Print(1, "%s%d", i ? " " : "", roots[i]);
    Abc_Print(1, ":");
    for (int id : leaves) Abc_Print(1, " %d", id);
    Abc_Print(1, ":");
    int nc = 1 << roots.size();
    Ids assumptions;
    for (int u = 0; u < (1 << leaves.size()); ++u) {
      unsigned mask = (1u << nc) - 1;
      if (observable) {
        assumptions.clear();
        for (size_t i = 0; i < leaves.size(); ++i)
          assumptions.push_back(value(leaves[i], u, leaves.size() - 1 - i));
        for (int c = 0; c < nc; ++c) {
          assumptions.resize(leaves.size());
          for (size_t i = 0; i < roots.size(); ++i)
            assumptions.push_back(value(forced[roots[i]], c, roots.size() - 1 - i));
          if (sat_solver_solve(sat, assumptions.data(), assumptions.data() + assumptions.size(),
                               0, 0, 0, 0) == l_True)
            mask &= ~(1u << c);
        }
      }
      Abc_Print(1, " %X", mask);
    }
    Abc_Print(1, "\n");
  }

 private:
  static lit value(int var, int word, size_t bit) { return toLitCond(var, !((word >> bit) & 1)); }
  sat_solver* sat;
  Ids forced;
  bool observable;
};

int argument(const char* text, int max) {
  char* end;
  long value = std::strtol(text, &end, 10);
  return *text && !*end && value >= 1 && value <= max ? int(value) : 0;
}
}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  int k = argc == 3 ? argument(argv[1], 6) : 0;
  int l = argc == 3 ? argument(argv[2], 4) : 0;
  if (k < 2 || !l) {
    Abc_Print(-2, "usage: lsv_kl_flex <k (2..6)> <l (1..4)>\n");
    return 1;
  }
  Abc_Ntk_t* ntk = Abc_FrameReadNtk(frame);
  if (!ntk || !Abc_NtkIsStrash(ntk) || !Abc_NtkIsComb(ntk)) {
    Abc_Print(-1, "lsv_kl_flex requires a combinational strashed AIG.\n");
    return 1;
  }
  for (const auto& item : Search(ntk, k, l).run()) {
    Miter miter(ntk, item.first);
    for (const auto& leaves : item.second) miter.print(item.first, leaves);
  }
  return 0;
}
