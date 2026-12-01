// PA2: KL cut enumeration and complete flexibility via an incremental SAT miter.
#include "sat/cnf/cnf.h"
#include "aig/gia/giaAig.h"
#include "proof/cec/cec.h"
#include "sat/bsat/satSolver.h"
#ifdef LSV_KL_CASE_DUMP
#include "base/io/ioAbc.h"
#endif
#include <cerrno>
#include <cstdlib>
#include <set>
#include <utility>
#include <queue>
#include <memory>
#include <array>
#ifdef LSV_KL_PROFILE
#include <chrono>
#endif
extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t*, int, int);
void Cec4_ManSetParams(Cec_ParFra_t*);
}

namespace {
struct Lsv_KlCut {
  std::vector<int> roots;
  Cut leaves;
};

class Lsv_KlEnumerator {
  struct Region {
    int root;
    Cut leaves;
    std::vector<int> nodes;
  };
  Abc_Ntk_t* ntk;
  int k, l, best = -1;
  std::vector<Region> regions;
  std::vector<std::vector<int>> containing, rooted;
  std::vector<std::array<std::vector<int>, 7>> byLeaf;
  std::vector<int> byCount[7];
  std::map<Cut, std::vector<int>> byLeaves;
  std::map<int, CutList> cuts;
  std::vector<const CutList*> leafCuts;
  mutable std::vector<unsigned> marks, possibleMarks, lookupMarks;
  mutable unsigned stamp = 0;
  mutable unsigned lookupStamp = 0;

  struct CutHash {
    size_t operator()(const Cut& cut) const noexcept {
      uint64_t hash = 1469598103934665603ULL ^ static_cast<unsigned>(cut.n);
      for (int id : cut) hash = (hash ^ static_cast<unsigned>(id)) * 1099511628211ULL;
      return static_cast<size_t>(hash);
    }
  };
  using CutSet = std::unordered_set<Cut, CutHash>;
  static bool hasSubset(const Cut& full, const CutList& other, const CutSet& index, unsigned sizes) {
    if (sizes & 1u) return true; // The other fanin is constant.
    if (index.find(full) != index.end()) return true;
    if (other.size() == 1)
      return std::includes(full.begin(), full.end(), other.front().begin(), other.front().end());
    // For a k-leaf cut, a union fits k iff the other cut is a subset. At most
    // 2^k (<=64) lookups replace its entire Cartesian row, and only one union
    // can result, regardless of how many matching subsets exist.
    for (unsigned bits = 1; bits + 1 < (1u << full.n); ++bits) {
      int count = __builtin_popcount(bits);
      if (!(sizes & (1u << count))) continue;
      Cut subset;
      for (int j = 0; j < full.n; ++j) if (bits & (1u << j)) subset.v[subset.n++] = full[j];
      if (index.find(subset) != index.end()) return true;
    }
    return false;
  }
  CutList discardDominated(CutList candidates) const {
    CutList kept;
    std::vector<uint64_t> signatures;
    kept.reserve(candidates.size());
    signatures.reserve(candidates.size());
    // A minimal global leaf set induces a minimal cut at EACH selected root.
    // Thus a cut containing another feasible cut as a strict subset can never
    // be the induced region of a valid KL cut. Pruning it in this DP is exact.
    for (int count = 0; count <= k; ++count) for (const Cut& cut : candidates) {
      if (cut.n != count) continue;
      uint64_t signature = 0;
      for (int id : cut)
        signature |= uint64_t(1) << ((static_cast<uint64_t>(id) * 11400714819323198485ULL) >> 58);
      bool dominated = false;
      for (size_t j = 0; j < kept.size() && kept[j].n < cut.n; ++j) {
        if ((signatures[j] & ~signature) != 0) continue;
        if (std::includes(cut.begin(), cut.end(), kept[j].begin(), kept[j].end())) {
          dominated = true; break;
        }
      }
      if (!dominated) { kept.push_back(cut); signatures.push_back(signature); }
    }
    return kept;
  }
  const CutList& nodeCuts(int id) {
    auto found = cuts.find(id);
    if (found != cuts.end()) return found->second;
    Abc_Obj_t* obj = Abc_NtkObj(ntk, id);
    CutList result;
    if (obj->Type == ABC_OBJ_CONST1) result.push_back(Cut());
    else {
      result.push_back(Cut(id));
      if (Abc_ObjIsNode(obj)) {
        const CutList& a = nodeCuts(Abc_ObjFaninId0(obj));
        const CutList& b = nodeCuts(Abc_ObjFaninId1(obj));
        CutSet indexA(a.begin(), a.end()), indexB(b.begin(), b.end()), seen;
        seen.reserve(a.size() + b.size());
        unsigned sizesA = 0, sizesB = 0;
        std::vector<const Cut*> smallA, smallB;
        for (const Cut& x : a) { sizesA |= 1u << x.n; if (x.n < k) smallA.push_back(&x); }
        for (const Cut& x : b) { sizesB |= 1u << x.n; if (x.n < k) smallB.push_back(&x); }
        for (const Cut& x : a) if (x.n == k && hasSubset(x, b, indexB, sizesB))
          if (seen.insert(x).second) result.push_back(x);
        for (const Cut& x : b) if (x.n == k && hasSubset(x, a, indexA, sizesA))
          if (seen.insert(x).second) result.push_back(x);
        for (const Cut* x : smallA) for (const Cut* y : smallB) {
          Cut merged;
          if (Lsv_MergeTwoCuts(*x, *y, k, merged) && seen.insert(merged).second) result.push_back(merged);
        }
      }
    }
    return cuts.emplace(id, discardDominated(std::move(result))).first->second;
  }
  void nextStamp() const {
    if (++stamp == 0) { std::fill(marks.begin(), marks.end(), 0); std::fill(possibleMarks.begin(), possibleMarks.end(), 0); ++stamp; }
  }
  bool covers(int id, const Cut& leaves, std::vector<int>& region) const {
    if (std::binary_search(leaves.begin(), leaves.end(), id)) return true;
    if (marks[id] == stamp) return true;
    marks[id] = stamp;
    Abc_Obj_t* obj = Abc_NtkObj(ntk, id);
    if (obj->Type == ABC_OBJ_CONST1) return true;
    if (Abc_ObjIsPi(obj)) return false;
    region.push_back(id);
    return covers(Abc_ObjFaninId0(obj), leaves, region) &&
           covers(Abc_ObjFaninId1(obj), leaves, region);
  }
  bool minimal(const std::vector<int>& roots, const Cut& leaves) const {
    for (int j = 0; j < leaves.n; ++j) {
      Cut reduced;
      for (int i = 0; i < leaves.n; ++i) if (i != j) reduced.v[reduced.n++] = leaves[i];
      nextStamp();
      std::vector<int> trial;
      bool covered = true;
      for (int v : roots) if (!covers(v, reduced, trial)) { covered = false; break; }
      if (covered) return false;
    }
    return true;
  }
  bool fanoutFree(const std::vector<int>& roots, const std::vector<int>& inside) const {
    nextStamp();
    for (int id : inside) marks[id] = stamp;
    for (int id : inside) {
      if (std::find(roots.begin(), roots.end(), id) != roots.end()) continue;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i)
        if (Abc_ObjIsPo(fanout) || marks[Abc_ObjId(fanout)] != stamp) return false;
    }
    return true;
  }
  static bool disjoint(const Cut& leaves, const std::vector<int>& inside) {
    for (int id : leaves) if (std::binary_search(inside.begin(), inside.end(), id)) return false;
    return true;
  }
  bool compatible(const Region& r, const std::vector<int>& roots,
                  const Cut& leaves, const std::vector<int>& inside) const {
    if (std::find(roots.begin(), roots.end(), r.root) != roots.end()) return false;
    Cut merged;
    return Lsv_MergeTwoCuts(leaves, r.leaves, k, merged) &&
           disjoint(leaves, r.nodes) && disjoint(r.leaves, inside);
  }
  bool inducedBoundary(int id, const Cut& leaves, int& area, unsigned& boundary) const {
    const int* leaf = std::lower_bound(leaves.begin(), leaves.end(), id);
    if (leaf != leaves.end() && *leaf == id) {
      boundary |= 1u << (leaf - leaves.begin());
      return true;
    }
    if (lookupMarks[id] == lookupStamp) return true;
    lookupMarks[id] = lookupStamp;
    Abc_Obj_t* node = Abc_NtkObj(ntk, id);
    if (node->Type == ABC_OBJ_CONST1) return true;
    if (Abc_ObjIsPi(node)) return false;
    ++area;
    return inducedBoundary(Abc_ObjFaninId0(node), leaves, area, boundary) &&
           inducedBoundary(Abc_ObjFaninId1(node), leaves, area, boundary);
  }
  int inducedRecord(int id, const Cut& leaves, size_t start) const {
    if (++lookupStamp == 0) {
      std::fill(lookupMarks.begin(), lookupMarks.end(), 0);
      ++lookupStamp;
    }
    int area = 0;
    unsigned boundary = 0;
    if (!inducedBoundary(id, leaves, area, boundary) || area == 0) return -1;
    Cut used;
    for (int j = 0; j < leaves.n; ++j)
      if (boundary & (1u << j)) used.v[used.n++] = leaves[j];
    const auto& list = rooted[id];
    auto first = std::lower_bound(list.begin(), list.end(), static_cast<int>(start));
    auto found = std::lower_bound(first, list.end(), area, [&](int index, int wanted) {
      const Region& record = regions[index];
      int size = static_cast<int>(record.nodes.size());
      return size > wanted || (size == wanted && record.leaves < used);
    });
    if (found == list.end() || static_cast<int>(regions[*found].nodes.size()) != area ||
        !(regions[*found].leaves == used)) return -1;
    return *found;
  }
  bool requiredRoots(size_t start, const std::vector<int>& roots, const Cut& leaves,
                     const std::vector<int>& inside, int remaining,
                     std::vector<int>& required) const {
    // With compatible records, a covered node can never turn into a leaf.
    // Every exposed interior node must either become a root or have all its
    // external fanouts enclosed by later compatible records.
    nextStamp();
    for (int id : inside) marks[id] = stamp;
    std::map<int, bool> canCover;
    for (int id : inside) {
      if (std::find(roots.begin(), roots.end(), id) != roots.end()) continue;
      bool forced = false;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i) {
        int f = Abc_ObjId(fanout);
        if (marks[f] == stamp) continue;
        if (Abc_ObjIsPo(fanout)) { forced = true; break; }
        auto cached = canCover.find(f);
        if (cached == canCover.end()) {
          bool possible = false;
          // A compatible later region containing f induces a compatible
          // subregion rooted at f. If its root differs from f, it contains
          // strictly more gates, so the subregion sorts later as well.
          // Conversely, selecting a compatible later region rooted at f
          // encloses f directly.
          if (leaves.n == k) {
            // With a full leaf budget, following the fanins until they
            // meet those leaves determines the only compatible region.
            possible = inducedRecord(f, leaves, start) >= 0;
          } else {
            const auto& list = rooted[f];
            for (auto it = std::lower_bound(list.begin(), list.end(), static_cast<int>(start));
                 it != list.end(); ++it) {
              if (compatible(regions[*it], roots, leaves, inside)) { possible = true; break; }
            }
          }
          cached = canCover.emplace(f, possible).first;
        }
        if (!cached->second) { forced = true; break; }
      }
      if (!forced) continue;
      // A root already inside S has a unique compatible per-root region.
      int promotion = inducedRecord(id, leaves, start);
      if (promotion < 0) return false;
      required.push_back(promotion);
      if (static_cast<int>(required.size()) > remaining) return false;
    }
    std::sort(required.begin(), required.end());
    return true;
  }
  bool leafUnionCanBeMinimal(const Cut& leaves) const {
    for (int id : leaves) {
      assert(leafCuts[id]);
      // If some other selected leaves already cut this leaf off from every
      // PI, this leaf is redundant for ANY roots. Adding more leaves cannot
      // restore its necessity. The DP retains every minimal cut, ordered by
      // cardinality, so a subset query is sufficient without a cone DFS.
      for (const Cut& below : *leafCuts[id]) {
        if (below.n >= leaves.n) break;
        if (below.n == 1 && below[0] == id) continue;
        if (std::includes(leaves.begin(), leaves.end(), below.begin(), below.end())) return false;
      }
    }
    return true;
  }
  bool extendLastRoot(size_t start, std::vector<int>& roots,
                      const Cut& leaves, const std::vector<int>& inside) {
    const std::vector<int>* promotions = nullptr;
    const std::vector<int>* coversFanout = nullptr;
    size_t fewest = regions.size() + 1;
    nextStamp();
    for (int id : inside) marks[id] = stamp;
    for (int id : inside) {
      if (std::find(roots.begin(), roots.end(), id) != roots.end()) continue;
      const auto& own = rooted[id];
      size_t ownCount = own.end() - std::lower_bound(own.begin(), own.end(), static_cast<int>(start));
      Abc_Obj_t* fanout;
      int j;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, j) {
        int target = Abc_ObjId(fanout);
        if (marks[target] == stamp) continue;
        const auto& cover = containing[target];
        size_t count = ownCount + (cover.end() -
            std::lower_bound(cover.begin(), cover.end(), static_cast<int>(start)));
        if (count < fewest) {
          fewest = count;
          promotions = &own;
          coversFanout = &cover;
        }
      }
    }
    if (!promotions) return false;
    // To close the chosen exposed edge, the last root must promote its
    // source or contribute a region containing its target. POs have no
    // containing regions. The final K4 check handles every remaining edge.
    auto promote = std::lower_bound(promotions->begin(), promotions->end(), static_cast<int>(start));
    auto cover = std::lower_bound(coversFanout->begin(), coversFanout->end(), static_cast<int>(start));
    int area = static_cast<int>(inside.size());
    while (promote != promotions->end() || cover != coversFanout->end()) {
      int index = promote == promotions->end() ? *cover :
                  cover == coversFanout->end() ? *promote : std::min(*promote, *cover);
      if (promote != promotions->end() && *promote == index) ++promote;
      if (cover != coversFanout->end() && *cover == index) ++cover;
      const Region& record = regions[index];
      if (area + static_cast<int>(record.nodes.size()) < best) break;
      if (std::find(roots.begin(), roots.end(), record.root) != roots.end()) continue;
      Cut merged;
      if (!Lsv_MergeTwoCuts(leaves, record.leaves, k, merged)) continue;
      if (!disjoint(leaves, record.nodes) || !disjoint(record.leaves, inside)) continue;
      std::vector<int> united;
      united.reserve(inside.size() + record.nodes.size());
      std::set_union(inside.begin(), inside.end(), record.nodes.begin(), record.nodes.end(),
                     std::back_inserter(united));
      roots.push_back(record.root);
      extend(index + 1, roots, merged, united);
      roots.pop_back();
    }
    return true;
  }
  void extendFixedLeaves(size_t start, size_t stop, std::vector<int>& roots,
                         const Cut& leaves, const std::vector<int>& inside, int remaining) {
    struct Candidate { int index, gain; };
    std::vector<int> indices;
    // With U full, only records whose complete leaf sets are subsets of U
    // can occur. Collect ALL later contributors, including those past stop:
    // stop restricts the next chosen record, not its subsequent companions.
    for (unsigned bits = 0; bits < (1u << leaves.n); ++bits) {
      Cut subset;
      for (int j = 0; j < leaves.n; ++j) if (bits & (1u << j)) subset.v[subset.n++] = leaves[j];
      auto found = byLeaves.find(subset);
      if (found == byLeaves.end()) continue;
      auto first = std::lower_bound(found->second.begin(), found->second.end(), static_cast<int>(start));
      indices.insert(indices.end(), first, found->second.end());
    }
    std::sort(indices.begin(), indices.end());
    indices.erase(std::unique(indices.begin(), indices.end()), indices.end());
    nextStamp();
    unsigned current = stamp;
    int possible = static_cast<int>(inside.size());
    for (int id : inside) marks[id] = possibleMarks[id] = current;
    std::vector<Candidate> candidates;
    for (int index : indices) {
      const Region& record = regions[index];
      if (!compatible(record, roots, leaves, inside)) continue;
      int gain = 0;
      for (int id : record.nodes) {
        if (marks[id] != current) ++gain;
        if (possibleMarks[id] != current) { possibleMarks[id] = current; ++possible; }
      }
      candidates.push_back({index, gain});
    }
    int area = static_cast<int>(inside.size());
    if (possible < best) return;
    // Each future region can add at most its marginal gain outside current S.
    // The sum of the r largest gains is an upper bound even when they overlap
    // each other or refer to the same root, so no independence is assumed.
    std::vector<std::array<int, 5>> suffix(candidates.size() + 1);
    std::array<int, 4> largest = {};
    for (size_t i = candidates.size(); i-- > 0;) {
      int value = candidates[i].gain;
      for (int j = 0; j < 4; ++j) if (value > largest[j]) std::swap(value, largest[j]);
      for (int j = 1; j <= remaining; ++j) suffix[i][j] = suffix[i][j - 1] + largest[j - 1];
    }
    for (size_t i = 0; i < candidates.size(); ++i) {
      const Candidate& c = candidates[i];
      if (static_cast<size_t>(c.index) >= stop) break;
      if (area + suffix[i][remaining] < best) break;
      if (area + c.gain + suffix[i + 1][remaining - 1] < best) continue;
      const Region& record = regions[c.index];
      std::vector<int> united;
      united.reserve(inside.size() + record.nodes.size());
      std::set_union(inside.begin(), inside.end(), record.nodes.begin(), record.nodes.end(),
                     std::back_inserter(united));
      roots.push_back(record.root);
      extend(c.index + 1, roots, leaves, united);
      roots.pop_back();
    }
  }
  void extend(size_t start, std::vector<int>& roots, const Cut& leaves,
              const std::vector<int>& inside) {
    int area = static_cast<int>(inside.size());
    if (!roots.empty() && area >= best && fanoutFree(roots, inside) && minimal(roots, leaves)) {
      if (area > best) { best = area; maximum.clear(); }
      std::vector<int> sorted(roots);
      std::sort(sorted.begin(), sorted.end());
      maximum.push_back({sorted, leaves});
    }
    const int remaining = l - static_cast<int>(roots.size());
    if (!remaining) return;
    if (remaining == 1 && extendLastRoot(start, roots, leaves, inside)) return;
    std::vector<int> required;
    if (!requiredRoots(start, roots, leaves, inside, remaining, required)) return;
    if (static_cast<int>(required.size()) == remaining) {
      for (int pos : required) roots.push_back(regions[pos].root);
      // Mandatory promotions add no gates/leaves: their cones are already in S.
      if (area >= best && fanoutFree(roots, inside) && minimal(roots, leaves)) {
        if (area > best) { best = area; maximum.clear(); }
        std::vector<int> sorted(roots);
        std::sort(sorted.begin(), sorted.end());
        maximum.push_back({sorted, leaves});
      }
      roots.resize(roots.size() - required.size());
      return;
    }
    const size_t stop = required.empty() ? regions.size() : static_cast<size_t>(required.front() + 1);
    if (leaves.n == k) {
      extendFixedLeaves(start, stop, roots, leaves, inside, remaining);
      return;
    }
    // A cut of size n can omit at most k-n current leaves. It appears
    // in at least one of any k-n+1 of their posting lists. Cuts that
    // fit entirely within the free slots need no shared leaf.
    std::vector<const std::vector<int>*> lists;
    int freeSlots = k - leaves.n;
    for (int count = 0; count <= freeSlots; ++count) lists.push_back(&byCount[count]);
    for (int count = freeSlots + 1; count <= k; ++count) {
      std::array<const std::vector<int>*, 6> postings;
      for (int j = 0; j < leaves.n; ++j) postings[j] = &byLeaf[leaves[j]][count];
      int required = k - count + 1;
      std::partial_sort(postings.begin(), postings.begin() + required, postings.begin() + leaves.n,
                        [](const std::vector<int>* a, const std::vector<int>* b) {
                          return a->size() < b->size();
                        });
      lists.insert(lists.end(), postings.begin(), postings.begin() + required);
    }
    std::vector<size_t> offsets(lists.size());
    using Entry = std::pair<int, int>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> queue;
    for (size_t j = 0; j < lists.size(); ++j) {
      const auto& list = *lists[j];
      offsets[j] = std::lower_bound(list.begin(), list.end(), static_cast<int>(start)) - list.begin();
      if (offsets[j] < list.size()) queue.push({list[offsets[j]], static_cast<int>(j)});
    }
    int previous = -1;
    while (!queue.empty()) {
      Entry entry = queue.top(); queue.pop();
      size_t pos = static_cast<size_t>(entry.first);
      int listId = entry.second;
      if (++offsets[listId] < lists[listId]->size())
        queue.push({(*lists[listId])[offsets[listId]], listId});
      if (entry.first == previous) continue;
      previous = entry.first;
      if (pos >= stop) break;
      const Region& record = regions[pos];
      // Sorted areas bound every later contribution; overlaps only reduce it.
      if (area + remaining * static_cast<int>(record.nodes.size()) < best) break;
      if (std::find(roots.begin(), roots.end(), record.root) != roots.end()) continue;
      Cut merged;
      if (!Lsv_MergeTwoCuts(leaves, record.leaves, k, merged)) continue;
      // A final KL cut induces mutually compatible per-root regions: no
      // global leaf can be inside any of them. Enumerating only compatible
      // records is complete and makes the region union grow monotonically.
      if (!disjoint(leaves, record.nodes) || !disjoint(record.leaves, inside)) continue;
      if (!roots.empty() && merged.n > leaves.n && !leafUnionCanBeMinimal(merged)) continue;
      std::vector<int> united;
      united.reserve(inside.size() + record.nodes.size());
      std::set_union(inside.begin(), inside.end(), record.nodes.begin(), record.nodes.end(),
                     std::back_inserter(united));
      roots.push_back(record.root);
      extend(pos + 1, roots, merged, united);
      roots.pop_back();
    }
  }
public:
  std::vector<Lsv_KlCut> maximum;
  Lsv_KlEnumerator(Abc_Ntk_t* p, int kk, int ll)
      : ntk(p), k(kk), l(ll), marks(Abc_NtkObjNumMax(p), 0),
        possibleMarks(Abc_NtkObjNumMax(p), 0), lookupMarks(Abc_NtkObjNumMax(p), 0) {}
  void run() {
#ifdef LSV_KL_PROFILE
    auto started = std::chrono::steady_clock::now();
#endif
    Abc_Obj_t* obj;
    int i;
    Abc_NtkForEachNode(ntk, obj, i) {
      int id = Abc_ObjId(obj);
      for (const Cut& u : nodeCuts(id)) {
        if (std::binary_search(u.begin(), u.end(), id)) continue;
        nextStamp();
        std::vector<int> inside;
        covers(id, u, inside);
        bool reached = true;
        for (int leaf : u) {
          Abc_Obj_t* fanout;
          int j;
          bool found = false;
          Abc_ObjForEachFanout(Abc_NtkObj(ntk, leaf), fanout, j)
            if (marks[Abc_ObjId(fanout)] == stamp) { found = true; break; }
          if (!found) { reached = false; break; }
        }
        if (!reached) continue;
        std::sort(inside.begin(), inside.end());
        regions.push_back({id, u, std::move(inside)});
      }
    }
#ifdef LSV_KL_PROFILE
    fprintf(stderr, "KL region generation %.6f s; records %zu\n",
            std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count(), regions.size());
#endif
    leafCuts.assign(Abc_NtkObjNumMax(ntk), nullptr);
    for (const auto& entry : cuts) leafCuts[entry.first] = &entry.second;
    std::sort(regions.begin(), regions.end(), [](const Region& a, const Region& b) {
      if (a.nodes.size() != b.nodes.size()) return a.nodes.size() > b.nodes.size();
      if (a.root != b.root) return a.root > b.root;
      return a.leaves < b.leaves;
    });
#ifdef LSV_KL_PROFILE
    fprintf(stderr, "KL region sorting %.6f s\n",
            std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count());
#endif
    containing.resize(Abc_NtkObjNumMax(ntk));
    rooted.resize(Abc_NtkObjNumMax(ntk));
    byLeaf.resize(Abc_NtkObjNumMax(ntk));
    for (size_t pos = 0; pos < regions.size(); ++pos) {
      rooted[regions[pos].root].push_back(static_cast<int>(pos));
      byCount[regions[pos].leaves.n].push_back(static_cast<int>(pos));
      byLeaves[regions[pos].leaves].push_back(static_cast<int>(pos));
      for (int id : regions[pos].leaves)
        byLeaf[id][regions[pos].leaves.n].push_back(static_cast<int>(pos));
      for (int id : regions[pos].nodes) containing[id].push_back(static_cast<int>(pos));
    }
#ifdef LSV_KL_PROFILE
    fprintf(stderr, "KL root regions %zu; largest %zu\n", regions.size(),
            regions.empty() ? 0 : regions.front().nodes.size());
#endif
    std::vector<int> roots, inside;
    extend(0, roots, Cut(), inside);
    // The SAT phase needs only the resulting cuts, not this large search index.
    leafCuts.clear();
    cuts.clear();
    std::vector<Region>().swap(regions);
    std::vector<std::vector<int>>().swap(containing);
    std::vector<std::vector<int>>().swap(rooted);
    decltype(byLeaf)().swap(byLeaf);
    for (auto& bucket : byCount) std::vector<int>().swap(bucket);
    byLeaves.clear();
  }
};

// Simulation supplies concrete counterexamples only, never proofs of allowance.
class Lsv_KlSimulation {
  Abc_Ntk_t* ntk;
  std::vector<int> order;
  std::vector<std::vector<uint64_t>> banks;
  static uint64_t randomWord(uint64_t& state) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state;
  }
  static uint64_t edge(const std::vector<uint64_t>& values, Abc_Obj_t* node, int j) {
    uint64_t v = values[Abc_ObjFaninId(node, j)];
    return Abc_ObjFaninC(node, j) ? ~v : v;
  }
  void evaluate(std::vector<uint64_t>& values) const {
    for (int id : order) {
      Abc_Obj_t* node = Abc_NtkObj(ntk, id);
      values[id] = edge(values, node, 0) & edge(values, node, 1);
    }
  }
  void process(const Lsv_KlCut& cut, const std::vector<uint64_t>& values,
               std::vector<unsigned>& forbidden, std::vector<char>& reached) const {
    const int m = static_cast<int>(cut.roots.size());
    std::vector<int> rootIndex(values.size(), -1), pending;
    std::vector<char> affected(values.size(), 0);
    for (int j = 0; j < m; ++j) {
      rootIndex[cut.roots[j]] = j;
      affected[cut.roots[j]] = 1;
      pending.push_back(cut.roots[j]);
    }
    for (size_t j = 0; j < pending.size(); ++j) {
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, pending[j]), fanout, i) {
        int id = Abc_ObjId(fanout);
        if (!affected[id]) { affected[id] = 1; pending.push_back(id); }
      }
    }
    std::vector<int> changedOrder;
    for (int id : order) if (affected[id]) changedOrder.push_back(id);
    int leafValues[64] = {};
    for (int id : cut.leaves) for (int bit = 0; bit < 64; ++bit)
      leafValues[bit] = (leafValues[bit] << 1) | ((values[id] >> bit) & 1);
    for (int bit = 0; bit < 64; ++bit) reached[leafValues[bit]] = 1;
    std::vector<uint64_t> changed(values);
    for (int c = 0; c < (1 << m); ++c) {
      for (int id : changedOrder) {
        int j = rootIndex[id];
        Abc_Obj_t* node = Abc_NtkObj(ntk, id);
        changed[id] = j >= 0 ? (((c >> (m - 1 - j)) & 1) ? ~uint64_t(0) : 0) :
                      edge(changed, node, 0) & edge(changed, node, 1);
      }
      uint64_t diff = 0;
      Abc_Obj_t* po;
      int j;
      Abc_NtkForEachPo(ntk, po, j)
        if (affected[Abc_ObjId(po)]) diff |= edge(values, po, 0) ^ edge(changed, po, 0);
      while (diff) {
        int bit = __builtin_ctzll(diff);
        forbidden[leafValues[bit]] |= 1u << c;
        diff &= diff - 1;
      }
    }
  }
public:
  explicit Lsv_KlSimulation(Abc_Ntk_t* p) : ntk(p) {
    Vec_Ptr_t* topo = Abc_NtkDfs(ntk, 1);
    Abc_Obj_t* node;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t*, topo, node, i) order.push_back(Abc_ObjId(node));
    Vec_PtrFree(topo);
    uint64_t state = 0x4b4c666c65783236ULL;
    for (int batch = 0; batch < 2; ++batch) {
      std::vector<uint64_t> values(Abc_NtkObjNumMax(ntk), 0);
      values[Abc_ObjId(Abc_AigConst1(ntk))] = ~uint64_t(0);
      Abc_NtkForEachPi(ntk, node, i) {
        uint64_t word = randomWord(state);
        if (batch) word &= randomWord(state);
        values[Abc_ObjId(node)] = (word & ~uint64_t(3)) | 2;
      }
      evaluate(values);
      banks.push_back(std::move(values));
    }
  }
  void observe(const Lsv_KlCut& cut, std::vector<unsigned>& forbidden,
               std::vector<char>& reached) const {
    for (const auto& bank : banks) process(cut, bank, forbidden, reached);
  }
  void witness(const Lsv_KlCut& cut, const std::vector<int>& inputs,
               std::vector<unsigned>& forbidden, std::vector<char>& reached) const {
    std::vector<uint64_t> values(Abc_NtkObjNumMax(ntk), 0);
    values[Abc_ObjId(Abc_AigConst1(ntk))] = ~uint64_t(0);
    Abc_Obj_t* pi;
    int i;
    Abc_NtkForEachPi(ntk, pi, i) values[Abc_ObjId(pi)] = inputs[i] ? ~uint64_t(0) : 0;
    evaluate(values);
    process(cut, values, forbidden, reached);
  }
};

// Exact ternary propagation under the ORIGINAL boundary assignment. Both
// directions of an AND are used; model guesses are never treated as constants.
static bool Lsv_KlPropagate(Abc_Ntk_t* ntk, const Lsv_KlCut& cut, int u, int original,
                            std::vector<int>& known) {
  known.assign(Abc_NtkObjNumMax(ntk), -1);
  std::vector<int> queue;
  bool consistent = true;
  auto assign = [&](int id, int value) {
    if (known[id] >= 0) { if (known[id] != value) consistent = false; }
    else { known[id] = value; queue.push_back(id); }
  };
  assign(Abc_ObjId(Abc_AigConst1(ntk)), 1);
  for (int j = 0; j < cut.leaves.n; ++j)
    assign(cut.leaves[j], (u >> (cut.leaves.n - 1 - j)) & 1);
  int m = static_cast<int>(cut.roots.size());
  for (int j = 0; j < m; ++j) assign(cut.roots[j], (original >> (m - 1 - j)) & 1);
  auto propagate = [&](Abc_Obj_t* gate) {
    if (!Abc_ObjIsNode(gate)) return;
    int a = Abc_ObjFaninId0(gate), b = Abc_ObjFaninId1(gate), z = Abc_ObjId(gate);
    int ca = Abc_ObjFaninC0(gate), cb = Abc_ObjFaninC1(gate);
    int av = known[a] < 0 ? -1 : known[a] ^ ca;
    int bv = known[b] < 0 ? -1 : known[b] ^ cb;
    if (av == 0 || bv == 0) assign(z, 0);
    else if (av == 1 && bv == 1) assign(z, 1);
    if (known[z] == 1) { assign(a, 1 ^ ca); assign(b, 1 ^ cb); }
    else if (known[z] == 0) {
      if (av == 1) assign(b, cb);
      if (bv == 1) assign(a, ca);
    }
  };
  for (size_t i = 0; i < queue.size() && consistent; ++i) {
    Abc_Obj_t* obj = Abc_NtkObj(ntk, queue[i]);
    propagate(obj);
    Abc_Obj_t* fanout;
    int j;
    Abc_ObjForEachFanout(obj, fanout, j) propagate(fanout);
  }
  return consistent;
}

// Own both copies' maps: ABC conversion helpers may overwrite pCopy/traversal IDs.
class Lsv_KlMiter {
  Abc_Ntk_t* miter = nullptr;
  Aig_Man_t* aig = nullptr;
  Cnf_Dat_t* cnf = nullptr;
  sat_solver* solver = nullptr;
  int nInputs = 0, nLeaves = 0, nRoots = 0;
  std::vector<int> originalValues;
  Abc_Ntk_t* source = nullptr;
  Lsv_KlCut sourceCut;
  int constantDiff = -1;
  bool singleQuery = false;
  Lsv_KlSimulation* simulation = nullptr;
  std::vector<int> rootInputs;
  unsigned pivotMask = 0;
  int contextLeaf = -1;
  unsigned contextForbidden = 0, contextAllowed = 0;
  bool contextComplete = false;
  std::map<unsigned, std::unique_ptr<Lsv_KlMiter>> contexts;

  static Abc_Obj_t* edge(const std::vector<Abc_Obj_t*>& map, Abc_Obj_t* obj, int i) {
    return Abc_ObjNotCond(map[Abc_ObjFaninId(obj, i)], Abc_ObjFaninC(obj, i));
  }
  int solve(std::vector<lit>& assumptions, int conflictLimit = 0) {
    lit empty = 0;
    lit* first = assumptions.empty() ? &empty : assumptions.data();
    return sat_solver_solve(solver, first, first + assumptions.size(), conflictLimit, 0, 0, 0);
  }
  lit piLit(int i, int value) const {
    return Abc_Var2Lit(cnf->pVarNums[Aig_ManCi(aig, i)->Id], !value);
  }
  lit poLit(int i, int value) const {
    return Abc_Var2Lit(cnf->pVarNums[Aig_ManCo(aig, i)->Id], !value);
  }

public:
  ~Lsv_KlMiter() {
    if (solver) sat_solver_delete(solver);
    if (cnf) Cnf_DataFree(cnf);
    if (aig) Aig_ManStop(aig);
    if (miter) Abc_NtkDelete(miter);
  }
  bool build(Abc_Ntk_t* ntk, const Lsv_KlCut& cut, int fixedU = -1, int fixedC = -1, Lsv_KlSimulation* sim = nullptr, unsigned fixedRootMask = ~0u) {
    simulation = sim;
    singleQuery = fixedU >= 0;
#ifdef LSV_KL_COFACTOR_TEST
    simulation = nullptr; // Exercise every nontrivial query through the cofactor path.
#endif
    source = ntk;
    sourceCut = cut;
    nInputs = Abc_NtkPiNum(ntk);
    nLeaves = cut.leaves.n;
    nRoots = static_cast<int>(cut.roots.size());
    rootInputs.assign(nRoots, -1);
    originalValues.assign(1u << nLeaves, 0);
    Lsv_TtEval evaluator(ntk);
    for (int id : cut.roots) {
      uint64_t truth = evaluator.truth(id, cut.leaves);
      for (size_t u = 0; u < originalValues.size(); ++u)
        originalValues[u] = (originalValues[u] << 1) | ((truth >> u) & 1);
    }
    std::vector<int> known;
    if (fixedU >= 0 && !Lsv_KlPropagate(ntk, cut, fixedU, originalValues[fixedU], known)) {
      constantDiff = 0;
      return true;
    }
    miter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    miter->pName = Extra_UtilStrsav("kl_flex");
    std::vector<Abc_Obj_t*> original(Abc_NtkObjNumMax(ntk), nullptr), changed(original), left(original);
    std::vector<char> affected(original.size(), 0), isRoot(original.size(), 0);
    int constant = Abc_ObjId(Abc_AigConst1(ntk));
    original[constant] = changed[constant] = left[constant] = Abc_AigConst1(miter);
    Abc_Obj_t* obj;
    int i;
    Abc_NtkForEachPi(ntk, obj, i) {
      int id = Abc_ObjId(obj);
      Abc_Obj_t* pi = Abc_NtkCreatePi(miter);
      if (fixedU >= 0 && known[id] >= 0) pi = Abc_ObjNotCond(Abc_AigConst1(miter), !known[id]);
      original[id] = changed[id] = left[id] = pi;
    }
    for (int j = 0; j < nRoots; ++j) {
      int v = cut.roots[j];
      isRoot[v] = 1;
      bool fixed = fixedU >= 0 && (fixedRootMask & (1u << (nRoots - 1 - j)));
      affected[v] = !fixed || (((fixedC ^ originalValues[fixedU]) >> (nRoots - 1 - j)) & 1);
      if (!fixed) {
        rootInputs[j] = Abc_NtkPiNum(miter);
        changed[v] = Abc_NtkCreatePi(miter);
      } else changed[v] = Abc_ObjNotCond(Abc_AigConst1(miter), !((fixedC >> (nRoots - 1 - j)) & 1));
      if (fixedU >= 0)
        left[v] = Abc_ObjNotCond(Abc_AigConst1(miter), !((originalValues[fixedU] >> (nRoots - 1 - j)) & 1));
    }
    if (fixedU >= 0) for (int j = 0; j < nLeaves; ++j) {
      int v = cut.leaves[j];
      left[v] = Abc_ObjNotCond(Abc_AigConst1(miter), !((fixedU >> (nLeaves - 1 - j)) & 1));
      if (Abc_ObjIsPi(Abc_NtkObj(ntk, v))) {
        // Restrict original PI leaves before hashing all copies. This is an
        // exact cofactor, and avoids asking SAT to rediscover those constants.
        original[v] = changed[v] = left[v];
      }
    }
    Abc_Aig_t* manager = static_cast<Abc_Aig_t*>(miter->pManFunc);
    Vec_Ptr_t* order = Abc_NtkDfs(ntk, 1);
    Vec_PtrForEachEntry(Abc_Obj_t*, order, obj, i) {
      int id = Abc_ObjId(obj);
      original[id] = Abc_AigAnd(manager, edge(original, obj, 0), edge(original, obj, 1));
      if (!isRoot[id]) affected[id] = affected[Abc_ObjFaninId0(obj)] || affected[Abc_ObjFaninId1(obj)];
      if (!left[id]) {
        left[id] = fixedU >= 0 && known[id] >= 0 ? Abc_ObjNotCond(Abc_AigConst1(miter), !known[id]) :
                   Abc_AigAnd(manager, edge(left, obj, 0), edge(left, obj, 1));
      }
      if (fixedU >= 0 && !affected[id] && known[id] >= 0)
        changed[id] = Abc_ObjNotCond(Abc_AigConst1(miter), !known[id]);
      if (!changed[id])
        changed[id] = Abc_AigAnd(manager, edge(changed, obj, 0), edge(changed, obj, 1));
    }
    Vec_PtrFree(order);
    Abc_Obj_t* diff = Abc_ObjNot(Abc_AigConst1(miter));
    Abc_NtkForEachPo(ntk, obj, i) {
      diff = Abc_AigOr(manager, diff,
                      Abc_AigXor(manager, edge(left, obj, 0), edge(changed, obj, 0)));
    }
    if (singleQuery) for (int j = 0; j < nLeaves; ++j)
      diff = Abc_AigAnd(manager, diff,
                       Abc_ObjNotCond(original[cut.leaves[j]], !((fixedU >> (nLeaves - 1 - j)) & 1)));
    if (Abc_ObjRegular(diff) == Abc_AigConst1(miter)) {
      constantDiff = Abc_ObjIsComplement(diff) ? 0 : 1;
      if (constantDiff == 0 || fixedU >= 0) return true;
    }
    Abc_ObjAddFanin(Abc_NtkCreatePo(miter), diff); // PO 0 = mismatch.
    if (!singleQuery) {
      for (int id : cut.leaves) Abc_ObjAddFanin(Abc_NtkCreatePo(miter), original[id]);
      for (int id : cut.roots) Abc_ObjAddFanin(Abc_NtkCreatePo(miter), original[id]);
    }
    aig = Abc_NtkToDar(miter, 0, 0);
    if (!aig) return false;
    // All outputs must remain unconstrained; queries set them by assumptions.
    cnf = Cnf_Derive(aig, singleQuery ? 0 : Aig_ManCoNum(aig));
    if (!cnf) return false;
    solver = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(cnf, 1, 0));
    if (singleQuery && !solver) { constantDiff = 0; return true; }
    return solver != nullptr;
  }
#ifdef LSV_KL_CASE_DUMP
  void dumpQuery(int u, int c) {
    Abc_Aig_t* manager = static_cast<Abc_Aig_t*>(miter->pManFunc);
    Abc_Obj_t* bad = Abc_ObjChild0(Abc_NtkPo(miter, 0));
    if (!singleQuery) for (int j = 0; j < nLeaves; ++j) {
      Abc_Obj_t* value = Abc_ObjChild0(Abc_NtkPo(miter, j + 1));
      bad = Abc_AigAnd(manager, bad,
                       Abc_ObjNotCond(value, !((u >> (nLeaves - 1 - j)) & 1)));
    }

    char name[] = "bad";
    Abc_Ntk_t* cone = Abc_NtkCreateCone(miter, Abc_ObjRegular(bad), name, 1);
    if (Abc_ObjIsComplement(bad)) Abc_ObjXorFaninC(Abc_NtkPo(cone, 0), 0);
    char aigName[] = "query.aig", cnfName[] = "query.cnf";
    Io_WriteAiger(cone, aigName, 0, 0, 0);
    Aig_Man_t* queryAig = Abc_NtkToDar(cone, 0, 0);
    Cnf_Dat_t* queryCnf = Cnf_Derive(queryAig, 0);
    Cnf_DataWriteIntoFile(queryCnf, cnfName, 0, nullptr, nullptr);
    FILE* file = fopen("query.json", "w");
    fprintf(file, "{\"u\":%d,\"c\":%d,\"original_c\":%d,\"source_gates\":%d,\"miter_gates\":%d,\"query_gates\":%d,\"variables\":%d,\"clauses\":%d,\"roots\":[",
            u, c, originalValues[u], Abc_NtkNodeNum(source), Abc_NtkNodeNum(miter),
            Abc_NtkNodeNum(cone), queryCnf->nVars, queryCnf->nClauses);
    for (int j = 0; j < nRoots; ++j) fprintf(file, "%s%d", j ? "," : "", sourceCut.roots[j]);
    fprintf(file, "],\"leaves\":[");
    for (int j = 0; j < nLeaves; ++j) fprintf(file, "%s%d", j ? "," : "", sourceCut.leaves[j]);
    fprintf(file, "]}\n");
    fclose(file);
    Cnf_DataFree(queryCnf);
    Aig_ManStop(queryAig);
    Abc_NtkDelete(cone);
  }
#endif
  bool sweep() {
    // Exact SAT sweeping, using the same parameters as ABC &fraig -C 1000.
    // Conflicts/time bound only the reduction effort, never the final verdict.
    Gia_Man_t* gia = Gia_ManFromAigSimple(aig);
    if (!gia) return false;
    Cec_ParFra_t parameters;
    Cec4_ManSetParams(&parameters);
    parameters.nBTLimit = 1000;
    parameters.TimeLimit = 5;
    Gia_Man_t* reduced = Cec_ManSatSweeping(gia, &parameters, 1);
    Gia_ManStop(gia);
    if (!reduced) return false;
    Aig_Man_t* newAig = Gia_ManToAigSimple(reduced);
    Gia_ManStop(reduced);
    if (!newAig) return false;
    assert(Aig_ManCiNum(newAig) == Aig_ManCiNum(aig));
    Cnf_Dat_t* newCnf = Cnf_Derive(newAig, 0);
    if (!newCnf) { Aig_ManStop(newAig); return false; }
    sat_solver* newSolver = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(newCnf, 1, 0));
#ifdef LSV_KL_PROFILE
    fprintf(stderr, "KL sweep gates %d -> %d\n", Aig_ManAndNum(aig), Aig_ManAndNum(newAig));
#endif
    sat_solver_delete(solver);
    Cnf_DataFree(cnf);
    Aig_ManStop(aig);
    aig = newAig; cnf = newCnf; solver = newSolver;
    if (!solver) constantDiff = 0;
    return true;
  }
  unsigned choosePivot() const {
    std::vector<unsigned> influence(Abc_NtkObjNumMax(source), 0);
    std::vector<int> costs(nRoots, 0);
    for (int j = 0; j < nRoots; ++j) influence[sourceCut.roots[j]] = 1u << j;
    Vec_Ptr_t* order = Abc_NtkDfs(source, 1);
    Abc_Obj_t* node;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t*, order, node, i) {
      int id = Abc_ObjId(node);
      // Every root is an independent forced signal: it stops influence from
      // other roots, even when the roots are nested in the original circuit.
      if (!influence[id]) influence[id] = influence[Abc_ObjFaninId0(node)] | influence[Abc_ObjFaninId1(node)];
      for (int j = 0; j < nRoots; ++j) if (influence[id] & (1u << j)) ++costs[j];
    }
    Vec_PtrFree(order);
    int chosen = std::max_element(costs.begin(), costs.end()) - costs.begin();
    return 1u << (nRoots - 1 - chosen);
  }
  bool blockRootAssignment(int value) {
    std::vector<lit> clause;
    for (int j = 0; j < nRoots; ++j) if (rootInputs[j] >= 0)
      clause.push_back(piLit(rootInputs[j], !((value >> (nRoots - 1 - j)) & 1)));
    // No free root input means this context contains exactly one root vector.
    // The caller marks it complete; ABC rejects an empty addclause range.
    if (clause.empty()) return false;
    return sat_solver_addclause(solver, clause.data(), clause.data() + clause.size()) != 0;
  }
  int cachedContextResult(int u, int c) const {
    if (contextLeaf != u || !pivotMask) return l_Undef;
    auto found = contexts.find(c & pivotMask);
    if (found == contexts.end()) return l_Undef;
    const Lsv_KlMiter& ctx = *found->second;
    if (ctx.constantDiff >= 0) return ctx.constantDiff ? l_True : l_False;
    if (ctx.contextForbidden & (1u << c)) return l_True;
    if ((ctx.contextAllowed & (1u << c)) || ctx.contextComplete) return l_False;
    return l_Undef;
  }
  int solveContext(int u, int c) {
    if (!pivotMask) pivotMask = choosePivot();
    if (contextLeaf != u) { contexts.clear(); contextLeaf = u; }
    unsigned key = c & pivotMask;
    auto& context = contexts[key];
    if (!context) {
      context.reset(new Lsv_KlMiter());
      if (!context->build(source, sourceCut, u, c, nullptr, pivotMask)) {
        context.reset();
        return l_Undef;
      }
      if (context->constantDiff < 0) {
        context->sweep();
        if (context->constantDiff < 0 && (static_cast<unsigned>(originalValues[u]) & pivotMask) == key) {
          // The original root vector is proved safe by K2, so it cannot be
          // a counterexample. Excluding it preserves every bad assignment.
          context->contextAllowed |= 1u << originalValues[u];
          if (!context->blockRootAssignment(originalValues[u])) context->contextComplete = true;
        }
      }
    }
    int cached = cachedContextResult(u, c);
    if (cached != l_Undef) return cached;
    std::vector<lit> noAssumptions;
    // Projected AllSAT: enumerate bad ROOT vectors, not PI models. Blocking a
    // proved-bad vector cannot affect queries for any other root vector. The
    // cache is checked before solving a blocked vector; UNKNOWN proves nothing.
    for (int round = 0; round < (1 << nRoots); ++round) {
      int status = context->solve(noAssumptions, 1000);
      if (status == l_Undef) break;
      if (status == l_False) { context->contextComplete = true; break; }
      int witness = static_cast<int>(key);
      for (int j = 0; j < nRoots; ++j) if (context->rootInputs[j] >= 0) {
        int var = context->cnf->pVarNums[Aig_ManCi(context->aig, context->rootInputs[j])->Id];
        if (sat_solver_var_value(context->solver, var)) witness |= 1 << (nRoots - 1 - j);
      }
      assert(witness != originalValues[u]);
      assert(!(context->contextForbidden & (1u << witness)));
      context->contextForbidden |= 1u << witness;
      if (!context->blockRootAssignment(witness)) { context->contextComplete = true; break; }
    }
    cached = cachedContextResult(u, c);
    if (cached != l_Undef) return cached;
    std::vector<lit> assumptions;
    for (int j = 0; j < nRoots; ++j) if (context->rootInputs[j] >= 0)
      assumptions.push_back(context->piLit(context->rootInputs[j], (c >> (nRoots - 1 - j)) & 1));
    int result = context->solve(assumptions, 10000);
    if (result == l_False) context->contextAllowed |= 1u << c;
    if (result == l_True) {
      context->contextForbidden |= 1u << c;
      if (!context->blockRootAssignment(c)) context->contextComplete = true;
    }
    return result;
  }
  int specialized(int u, int c) {
#ifdef LSV_KL_CASE_TARGET_C
    u = LSV_KL_CASE_TARGET_U;
    c = LSV_KL_CASE_TARGET_C;
#endif
    int cached = cachedContextResult(u, c);
    if (cached != l_Undef) return cached;
    // Cofactor both copies under the original U assignment and constant root
    // vectors. Keep a separate unmodified copy for the U reachability constraint.
    // A leaf downstream of a forced root must NOT be fixed in the changed copy.
    Lsv_KlMiter cofactor;
    if (!cofactor.build(source, sourceCut, u, c)) return l_Undef;
    if (cofactor.constantDiff >= 0) return cofactor.constantDiff ? l_True : l_False;
#ifdef LSV_KL_CASE_DUMP
    cofactor.dumpQuery(u, c);
    return l_Undef; // Diagnostic extraction, never a claimed flexibility result.
#endif
    std::vector<lit> query;
#if defined(LSV_KL_SWEEP_TEST) || defined(LSV_KL_CONTEXT_TEST)
    int result = l_Undef;
#else
    int result = cofactor.solve(query, 1000);
#endif
    if (result != l_Undef) return result;
#if !defined(LSV_KL_SWEEP_TEST) && !defined(LSV_KL_NO_CONTEXT)
    result = solveContext(u, c);
    if (result != l_Undef) return result;
#endif
    if (cofactor.sweep() && cofactor.constantDiff == 0) return l_False;
    return cofactor.solve(query);
  }
  bool flexibility(std::vector<unsigned>& masks) {
    masks.assign(1u << nLeaves, 0);
    if (constantDiff == 0) {
      std::fill(masks.begin(), masks.end(), (1u << (1 << nRoots)) - 1);
      return true;
    }
    std::vector<unsigned> forbidden(1u << nLeaves, 0);
    std::vector<char> reached(1u << nLeaves, 0);
    if (simulation) simulation->observe(sourceCut, forbidden, reached);
    for (int u = 0; u < (1 << nLeaves); ++u) {
      std::vector<lit> base;
      for (int j = 0; j < nLeaves; ++j)
        base.push_back(poLit(j + 1, (u >> (nLeaves - 1 - j)) & 1));
      // K2 makes the original roots deterministic functions of U. These
      // redundant assumptions expose that fact directly to unit propagation.
      for (int j = 0; j < nRoots; ++j)
        base.push_back(poLit(nLeaves + 1 + j, (originalValues[u] >> (nRoots - 1 - j)) & 1));
      if (!reached[u]) {
        int reachable = solve(base);
        if (reachable == l_Undef) return false;
        if (reachable == l_False) {
          masks[u] = (1u << (1 << nRoots)) - 1;
          continue;
        }
        if (simulation) {
          std::vector<int> inputs;
          for (int i = 0; i < nInputs; ++i)
            inputs.push_back(sat_solver_var_value(solver, cnf->pVarNums[Aig_ManCi(aig, i)->Id]));
          simulation->witness(sourceCut, inputs, forbidden, reached);
        }
      }
      assert(!(forbidden[u] & (1u << originalValues[u])));
      for (int c = 0; c < (1 << nRoots); ++c) {
        if (forbidden[u] & (1u << c)) continue;
        if (c == originalValues[u]) { masks[u] |= 1u << c; continue; }
        int cached = cachedContextResult(u, c);
        if (cached != l_Undef) {
          if (cached == l_False) masks[u] |= 1u << c;
          continue;
        }
        std::vector<lit> query(base);
        query.push_back(poLit(0, 1));
        for (int j = 0; j < nRoots; ++j)
          query.push_back(piLit(nInputs + j, (c >> (nRoots - 1 - j)) & 1));
#ifdef LSV_KL_COFACTOR_TEST
        int result = specialized(u, c);
#else
        int result = solve(query, 1000);
        if (result == l_Undef) {
#ifdef LSV_KL_PROFILE
          fprintf(stderr, "KL cofactor fallback u=%d c=%d\n", u, c);
#endif
          result = specialized(u, c);
        }
#endif
        if (result == l_Undef) return false;
        if (result == l_False) masks[u] |= 1u << c;
      }
    }
    return true;
  }
};
// K4 makes every signal leaving S pass through an exit root. Once all exits
// are forced, forcing additional roots inside S cannot influence any PO.
// U remains the ORIGINAL leaf assignment, including when U depends on roots.
static Lsv_KlCut Lsv_KlExitQuery(Abc_Ntk_t* ntk, const Lsv_KlCut& cut) {
  std::vector<char> inside(Abc_NtkObjNumMax(ntk), 0);
  std::vector<int> stack(cut.roots), region;
  while (!stack.empty()) {
    int id = stack.back(); stack.pop_back();
    if (inside[id] || std::binary_search(cut.leaves.begin(), cut.leaves.end(), id)) continue;
    Abc_Obj_t* node = Abc_NtkObj(ntk, id);
    if (node->Type == ABC_OBJ_CONST1) continue;
    assert(Abc_ObjIsNode(node)); // K2: no uncovered PI is allowed.
    inside[id] = 1;
    region.push_back(id);
    stack.push_back(Abc_ObjFaninId0(node));
    stack.push_back(Abc_ObjFaninId1(node));
  }
  Lsv_KlCut query;
  query.leaves = cut.leaves;
  for (int id : region) {
    Abc_Obj_t* fanout;
    int i;
    bool exits = false;
    Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i)
      if (Abc_ObjIsPo(fanout) || !inside[Abc_ObjId(fanout)]) { exits = true; break; }
    if (exits) {
      assert(std::binary_search(cut.roots.begin(), cut.roots.end(), id)); // K4.
      query.roots.push_back(id);
    }
  }
  std::sort(query.roots.begin(), query.roots.end());
  return query;
}

static std::vector<unsigned> Lsv_KlExpandMasks(const Lsv_KlCut& cut,
                                              const Lsv_KlCut& query,
                                              const std::vector<unsigned>& reduced) {
  int m = static_cast<int>(cut.roots.size());
  std::vector<unsigned> masks(reduced.size(), 0);
  for (int c = 0; c < (1 << m); ++c) {
    int projected = 0;
    for (int id : query.roots) {
      int j = std::lower_bound(cut.roots.begin(), cut.roots.end(), id) - cut.roots.begin();
      assert(j < m && cut.roots[j] == id);
      projected = (projected << 1) | ((c >> (m - 1 - j)) & 1);
    }
    for (size_t u = 0; u < masks.size(); ++u)
      if (reduced[u] & (1u << projected)) masks[u] |= 1u << c;
  }
  return masks;
}

} // namespace

static int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  int bounds[2];
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l> (2 <= k <= 6, 1 <= l <= 4)\n");
    return 1;
  }
  for (int i = 0; i < 2; ++i) {
    char* end;
    errno = 0;
    long value = strtol(argv[i + 1], &end, 10);
    if (errno || end == argv[i + 1] || *end || value < (i ? 1 : 2) || value > (i ? 4 : 6)) {
      Abc_Print(-2, "usage: lsv_kl_flex <k> <l> (2 <= k <= 6, 1 <= l <= 4)\n");
      return 1;
    }
    bounds[i] = static_cast<int>(value);
  }
  Abc_Ntk_t* ntk = Abc_FrameReadNtk(frame);
  if (!ntk || !Abc_NtkIsStrash(ntk) || Abc_NtkLatchNum(ntk)) {
    Abc_Print(-1, "lsv_kl_flex requires a combinational AIG; read a circuit and run strash first.\n");
    return 1;
  }
  Lsv_KlEnumerator enumeration(ntk, bounds[0], bounds[1]);
#ifdef LSV_KL_PROFILE
  auto profileStart = std::chrono::steady_clock::now();
#endif
  enumeration.run();
#ifdef LSV_KL_PROFILE
  fprintf(stderr, "KL enumeration %.6f s; maximum cuts %zu\n",
          std::chrono::duration<double>(std::chrono::steady_clock::now() - profileStart).count(),
          enumeration.maximum.size());
#endif
  Lsv_KlSimulation simulation(ntk);
  std::vector<Lsv_KlCut> queries;
  std::map<std::pair<std::vector<int>, Cut>, std::vector<unsigned>> cache;
  for (const Lsv_KlCut& cut : enumeration.maximum) {
    queries.push_back(Lsv_KlExitQuery(ntk, cut));
    cache.emplace(std::make_pair(queries.back().roots, cut.leaves), std::vector<unsigned>());
  }
#ifdef LSV_KL_PROFILE
  fprintf(stderr, "KL unique exit queries %zu for %zu maximum cuts\n", cache.size(), queries.size());
#endif
#ifdef LSV_KL_QUERY_STUDY
  // Diagnostic-only ablation: the same first div query group for each backend.
  if (queries.empty() || queries.front().roots.size() != 4) return 1;
  {
    Lsv_KlMiter probe;
    if (!probe.build(ntk, queries.front())) return 1;
    for (int c = 8; c < 16; ++c) {
      auto begin = std::chrono::steady_clock::now();
      int result = probe.specialized(0, c);
      printf("QUERY u=0 c=%d result=%s seconds=%.6f\n", c,
             result == l_True ? "SAT" : result == l_False ? "UNSAT" : "UNKNOWN",
             std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count());
      fflush(stdout);
      if (result == l_Undef) return 1;
    }
  }
  return 0;
#endif
  for (size_t cutIndex = 0; cutIndex < enumeration.maximum.size(); ++cutIndex) {
    const Lsv_KlCut& cut = enumeration.maximum[cutIndex];
    const Lsv_KlCut& query = queries[cutIndex];
    std::vector<unsigned>& reduced = cache.at(std::make_pair(query.roots, cut.leaves));
    if (reduced.empty()) {
      Lsv_KlMiter miter;
      if (!miter.build(ntk, query, -1, -1, &simulation) || !miter.flexibility(reduced)) {
        Abc_Print(-1, "lsv_kl_flex: SAT construction or solving failed.\n");
        return 1;
      }
    }
    std::vector<unsigned> masks = Lsv_KlExpandMasks(cut, query, reduced);
#ifdef LSV_KL_PROFILE
    fprintf(stderr, "KL cut done: total %.6f s\n",
            std::chrono::duration<double>(std::chrono::steady_clock::now() - profileStart).count());
#endif
    for (size_t j = 0; j < cut.roots.size(); ++j)
      printf("%s%d", j ? " " : "", cut.roots[j]);
    printf(":");
    for (int id : cut.leaves) printf(" %d", id);
    printf(":");
    for (unsigned mask : masks) printf(" %X", mask);
    printf("\n");
  }
  return 0;
}
