#include "lsvCuts.h"
#include "base/main/main.h"
#include "sat/glucose/AbcGlucose.h"
#include "sat/cadical/ccadical.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <memory>
#include <random>
#include <set>
#include <vector>

namespace {

using Cut = Lsv_Cut;
using Region = std::vector<int>;
using Winners = std::map<Cut, std::set<Cut>>;

struct Span {
  const int* ptr = nullptr;
  size_t len = 0;
  const int* begin() const { return ptr; }
  const int* end() const { return ptr + len; }
  size_t size() const { return len; }
  bool empty() const { return len == 0; }
};

inline bool containsSorted(const int* begin, const int* end, int id) {
  return std::binary_search(begin, end, id);
}

inline Cut subsetCut(const Cut& ids, unsigned mask) {
  Cut selected;
  for (uint8_t i = 0; i < ids.len; ++i)
    if ((mask >> i) & 1u) selected.push_back(ids[i]);
  return selected;
}

inline uint64_t splitmix64(uint64_t x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

// Flat open-addressed map from 64-bit packed pair (u << 32 | v) to a Span.
class PairIndex {
 public:
  struct Slot {
    uint64_t key = ~uint64_t(0);
    uint32_t off = 0;
    uint32_t len = 0;
  };

  void reserveKeys(size_t expectedKeys) {
    size_t cap = 16;
    while (cap < expectedKeys * 2) cap <<= 1;
    slots.assign(cap, Slot{});
    mask = cap - 1;
  }

  void countKey(uint64_t key) {
    size_t idx = splitmix64(key) & mask;
    while (slots[idx].key != ~uint64_t(0) && slots[idx].key != key)
      idx = (idx + 1) & mask;
    if (slots[idx].key == ~uint64_t(0)) slots[idx].key = key;
    ++slots[idx].len;
  }

  uint32_t finalizeOffsets(uint32_t startOffset) {
    for (auto& s : slots) {
      if (s.key != ~uint64_t(0)) {
        s.off = startOffset;
        startOffset += s.len;
        s.len = 0;
      }
    }
    return startOffset;
  }

  void pushKey(uint64_t key, int pos, std::vector<int>& pool) {
    size_t idx = splitmix64(key) & mask;
    while (slots[idx].key != key) idx = (idx + 1) & mask;
    pool[slots[idx].off + slots[idx].len++] = pos;
  }

  Span find(int u, int v, const std::vector<int>& pool) const {
    if (slots.empty()) return {};
    uint64_t key = (uint64_t(uint32_t(u)) << 32) | uint32_t(v);
    size_t idx = splitmix64(key) & mask;
    while (slots[idx].key != ~uint64_t(0)) {
      if (slots[idx].key == key)
        return {pool.data() + slots[idx].off, slots[idx].len};
      idx = (idx + 1) & mask;
    }
    return {};
  }

 private:
  std::vector<Slot> slots;
  size_t mask = 0;
};

// Flat open-addressed map from exact Cut to a Span.
class ExactCutIndex {
 public:
  struct Slot {
    Cut key;
    uint32_t off = 0;
    uint32_t len = 0;
    bool used = false;
  };

  void reserveKeys(size_t expectedKeys) {
    size_t cap = 16;
    while (cap < expectedKeys * 2 + 8) cap <<= 1;
    slots.assign(cap, Slot{});
    mask = cap - 1;
  }

  void countKey(const Cut& key) {
    size_t idx = hasher(key) & mask;
    while (slots[idx].used && slots[idx].key != key)
      idx = (idx + 1) & mask;
    if (!slots[idx].used) {
      slots[idx].used = true;
      slots[idx].key = key;
    }
    ++slots[idx].len;
  }

  uint32_t finalizeOffsets(uint32_t startOffset) {
    for (auto& s : slots) {
      if (s.used) {
        s.off = startOffset;
        startOffset += s.len;
        s.len = 0;
      }
    }
    return startOffset;
  }

  void pushKey(const Cut& key, int pos, std::vector<int>& pool) {
    size_t idx = hasher(key) & mask;
    while (slots[idx].key != key) idx = (idx + 1) & mask;
    pool[slots[idx].off + slots[idx].len++] = pos;
  }

  Span find(const Cut& key, const std::vector<int>& pool) const {
    if (slots.empty()) return {};
    size_t idx = hasher(key) & mask;
    while (slots[idx].used) {
      if (slots[idx].key == key)
        return {pool.data() + slots[idx].off, slots[idx].len};
      idx = (idx + 1) & mask;
    }
    return {};
  }

 private:
  std::vector<Slot> slots;
  size_t mask = 0;
  Lsv_CutHash hasher;
};

struct Candidate {
  int root;
  Cut leaves;
  uint32_t regOff;
  uint32_t regLen;
  uint64_t regionSig;

  int size() const { return int(regLen); }
};

class Search {
 public:
  Search(Abc_Ntk_t* network, int k, int l)
      : ntk(network),
        k(k),
        l(l),
        maxId(Abc_NtkObjNumMax(network)),
        drivesPo(maxId, 0),
        isPi(maxId, 0) {
    Abc_Obj_t* obj;
    int i;
    Abc_NtkForEachPi(ntk, obj, i) isPi[obj->Id] = 1;
    Abc_NtkForEachPo(ntk, obj, i) drivesPo[Abc_ObjFaninId0(obj)] = 1;
  }

  Winners run() {
    std::vector<Lsv_CutSet> cuts;
    Lsv_NtkEnumerateCuts(ntk, k, cuts);

    Abc_Obj_t* obj;
    int i;
    if (l == 1) {
      // Single-root fast path: evaluate on the fly without storing Candidates.
      Abc_NtkForEachNode(ntk, obj, i) {
        const Cut roots{obj->Id};
        for (const auto& leaves : cuts[obj->Id]) {
          if (Lsv_CutContains(leaves, obj->Id)) continue;
          int poInterior = 0;
          uint8_t touched = collect(roots, leaves, poInterior);
          int sz = int(area.size());
          if (sz < best || poInterior > 0) continue;
          if (touched != ((1u << leaves.len) - 1u)) continue;
          if (!fanoutFree(roots)) continue;
          considerVerified(roots, leaves, sz);
        }
      }
      return std::move(winners);
    }

    // Multi-root path: gather pruned single-root candidates and also record 1-root winners.
    Abc_NtkForEachNode(ntk, obj, i) {
      const Cut roots{obj->Id};
      for (const auto& leaves : cuts[obj->Id]) {
        if (Lsv_CutContains(leaves, obj->Id)) continue;
        int poInterior = 0;
        uint8_t touched = collect(roots, leaves, poInterior);
        int sz = int(area.size());
        if (sz >= best && poInterior == 0 && touched == ((1u << leaves.len) - 1u) &&
            fanoutFree(roots)) {
          considerVerified(roots, leaves, sz);
        }
        // Each PO-driving interior node must become a root in the final KL cut.
        if (poInterior > l - 1) continue;

        std::sort(area.begin(), area.end());
        uint64_t rSig = 0;
        for (int id : area) rSig |= uint64_t(1) << (static_cast<unsigned>(id) & 63u);
        uint32_t off = uint32_t(regionPool.size());
        regionPool.insert(regionPool.end(), area.begin(), area.end());
        choices.push_back({obj->Id, leaves, off, uint32_t(area.size()), rSig});
      }
    }
    cuts.clear();
    cuts.shrink_to_fit();
    if (choices.empty()) return std::move(winners);

    std::sort(choices.begin(), choices.end(), [](const Candidate& a, const Candidate& b) {
      return a.size() > b.size();
    });
    const int largest = choices.front().size();
    choices.erase(std::remove_if(choices.begin(), choices.end(), [&](const Candidate& c) {
      return c.size() + (l - 1LL) * largest < best;
    }), choices.end());
    if (choices.empty()) return std::move(winners);

    buildIndex();

    std::vector<int> initRegion;
    for (int pos = 0; pos < int(choices.size()); ++pos) {
      const auto& choice = choices[pos];
      if (l * static_cast<long long>(choice.size()) < best) break;
      Span reg = candidateRegion(choice);
      initRegion.assign(reg.begin(), reg.end());
      extend(pos + 1, Cut{choice.root}, choice.leaves, initRegion, choice.regionSig);
    }
    return std::move(winners);
  }

 private:
  Abc_Ntk_t* ntk;
  int k, l, maxId, best = 0;
  std::vector<uint8_t> drivesPo, isPi;
  std::vector<int> regionPool;
  std::vector<Candidate> choices;

  // Flat CSR indexes replacing unordered_map<vector<int>, vector<int>>.
  std::vector<uint32_t> covOff, rootOff, oneOff;
  std::vector<int> covPool, rootPool, onePool, pairPool, exactPool;
  std::array<std::vector<int>, 7> bySize;
  std::array<PairIndex, 7> byPair;
  std::array<ExactCutIndex, 7> byExact;
  bool lazyBucketBuilt = false;

  Winners winners;
  Region area, stack;
  std::array<Region, 5> regionBuf;

  Span candidateRegion(const Candidate& c) const {
    return {regionPool.data() + c.regOff, c.regLen};
  }
  Span rootedSpan(int id) const {
    return {rootPool.data() + rootOff[id], rootOff[id + 1] - rootOff[id]};
  }
  Span coveringSpan(int id) const {
    return {covPool.data() + covOff[id], covOff[id + 1] - covOff[id]};
  }
  Span oneSpan(int n, int leafId) const {
    size_t idx = size_t(n) * size_t(maxId) + size_t(leafId);
    return {onePool.data() + oneOff[idx], oneOff[idx + 1] - oneOff[idx]};
  }

  void buildIndex() {
    const int nChoices = int(choices.size());
    covOff.assign(maxId + 1, 0);
    rootOff.assign(maxId + 1, 0);
    size_t sizeCounts[7] = {};
    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& c = choices[pos];
      ++rootOff[c.root + 1];
      ++sizeCounts[c.leaves.len];
      Span reg = candidateRegion(c);
      for (int id : reg) ++covOff[id + 1];
    }
    for (int id = 0; id < maxId; ++id) {
      rootOff[id + 1] += rootOff[id];
      covOff[id + 1] += covOff[id];
    }
    rootPool.resize(rootOff[maxId]);
    covPool.resize(covOff[maxId]);
    std::vector<uint32_t> rCur = rootOff, cCur = covOff;

    for (int n = 0; n <= k; ++n) {
      bySize[n].reserve(sizeCounts[n]);
      if (n >= 3 && sizeCounts[n] > 0) byExact[n].reserveKeys(sizeCounts[n]);
    }
    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& c = choices[pos];
      rootPool[rCur[c.root]++] = pos;
      Span reg = candidateRegion(c);
      for (int id : reg) covPool[cCur[id]++] = pos;
      bySize[c.leaves.len].push_back(pos);
      if (c.leaves.len >= 3) byExact[c.leaves.len].countKey(c.leaves);
    }
    uint32_t exactTotal = 0;
    for (int n = 3; n <= k; ++n)
      if (sizeCounts[n] > 0) exactTotal = byExact[n].finalizeOffsets(exactTotal);
    exactPool.resize(exactTotal);
    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& c = choices[pos];
      if (c.leaves.len >= 3) byExact[c.leaves.len].pushKey(c.leaves, pos, exactPool);
    }
  }

  // Lazily build 1-leaf and 2-leaf buckets only if `extend` reaches a state with no exposed edges.
  void ensureSubsetBuckets() {
    if (lazyBucketBuilt) return;
    lazyBucketBuilt = true;
    const int nChoices = int(choices.size());
    oneOff.assign(size_t(7) * size_t(maxId) + 1, 0);
    size_t pairCounts[7] = {};
    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& leaves = choices[pos].leaves;
      int n = leaves.len;
      for (uint8_t i = 0; i < leaves.len; ++i)
        ++oneOff[size_t(n) * size_t(maxId) + size_t(leaves[i]) + 1];
      if (n >= 2) pairCounts[n] += size_t(n) * size_t(n - 1) / 2;
    }
    for (size_t i = 0; i + 1 < oneOff.size(); ++i) oneOff[i + 1] += oneOff[i];
    onePool.resize(oneOff.back());
    std::vector<uint32_t> oCur = oneOff;

    for (int n = 2; n <= k; ++n)
      if (pairCounts[n] > 0) byPair[n].reserveKeys(pairCounts[n]);

    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& leaves = choices[pos].leaves;
      int n = leaves.len;
      for (uint8_t i = 0; i < leaves.len; ++i) {
        onePool[oCur[size_t(n) * size_t(maxId) + size_t(leaves[i])]++] = pos;
        for (uint8_t j = i + 1; j < leaves.len; ++j) {
          uint64_t key = (uint64_t(uint32_t(leaves[i])) << 32) | uint32_t(leaves[j]);
          byPair[n].countKey(key);
        }
      }
    }
    uint32_t pairTotal = 0;
    for (int n = 2; n <= k; ++n)
      if (pairCounts[n] > 0) pairTotal = byPair[n].finalizeOffsets(pairTotal);
    pairPool.resize(pairTotal);
    for (int pos = 0; pos < nChoices; ++pos) {
      const auto& leaves = choices[pos].leaves;
      int n = leaves.len;
      for (uint8_t i = 0; i < leaves.len; ++i) {
        for (uint8_t j = i + 1; j < leaves.len; ++j) {
          uint64_t key = (uint64_t(uint32_t(leaves[i])) << 32) | uint32_t(leaves[j]);
          byPair[n].pushKey(key, pos, pairPool);
        }
      }
    }
  }

  Span lookupExactChoiceLeaves(const Cut& shared) {
    int n = shared.len;
    if (n == 0) return {bySize[0].data(), bySize[0].size()};
    if (n == 1) {
      ensureSubsetBuckets();
      return oneSpan(1, shared[0]);
    }
    if (n == 2) {
      ensureSubsetBuckets();
      return byPair[2].find(shared[0], shared[1], pairPool);
    }
    return byExact[n].find(shared, exactPool);
  }

  // Mark precisely the ANDs above the cut boundary and return bitmask of directly touched leaves.
  uint8_t collect(const Cut& roots, const Cut& leaves, int& poInterior) {
    Abc_NtkIncrementTravId(ntk);
    area.clear();
    poInterior = 0;
    uint8_t touched = 0;
    stack.assign(roots.begin(), roots.end());
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      if (Lsv_CutContains(leaves, id)) {
        for (uint8_t idx = 0; idx < leaves.len; ++idx)
          if (leaves[idx] == id) touched |= uint8_t(1u << idx);
        continue;
      }
      Abc_Obj_t* node = Abc_NtkObj(ntk, id);
      if (Abc_NodeIsTravIdCurrent(node) || !Abc_ObjIsNode(node)) continue;
      Abc_NodeSetTravIdCurrent(node);
      area.push_back(id);
      if (drivesPo[id] && !Lsv_CutContains(roots, id)) ++poInterior;
      stack.push_back(Abc_ObjFaninId0(node));
      stack.push_back(Abc_ObjFaninId1(node));
    }
    return touched;
  }

  // Assuming `removed` is reached from `roots` without hitting `leaves \ {removed}`,
  // check whether `removed` has a path to a PI avoiding `leaves \ {removed}`.
  bool reachesPiAvoidingOthers(const Cut& leaves, int removed) {
    if (isPi[removed]) return true;
    Abc_NtkIncrementTravId(ntk);
    stack.clear();
    stack.push_back(removed);
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      if (id != removed && Lsv_CutContains(leaves, id)) continue;
      if (isPi[id]) return true;
      Abc_Obj_t* node = Abc_NtkObj(ntk, id);
      if (Abc_NodeIsTravIdCurrent(node) || !Abc_ObjIsNode(node)) continue;
      Abc_NodeSetTravIdCurrent(node);
      stack.push_back(Abc_ObjFaninId0(node));
      stack.push_back(Abc_ObjFaninId1(node));
    }
    return false;
  }

  bool fanoutFree(const Cut& roots) const {
    for (int id : area) {
      if (Lsv_CutContains(roots, id)) continue;
      if (drivesPo[id]) return false;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i)
        if (!Abc_NodeIsTravIdCurrent(fanout)) return false;
    }
    return true;
  }

  void considerVerified(const Cut& roots, const Cut& leaves, int size) {
    for (int id : leaves)
      if (!reachesPiAvoidingOthers(leaves, id)) return;
    if (size > best) winners.clear();
    best = size;
    winners[roots].insert(leaves);
  }

  void considerMulti(const Cut& roots, const Cut& leaves, int size) {
    int poInterior = 0;
    uint8_t touched = collect(roots, leaves, poInterior);
    if (touched != ((1u << leaves.len) - 1u)) return;
    considerVerified(roots, leaves, size);
  }

  void extend(int start, const Cut& roots, const Cut& leaves,
              const Region& region, uint64_t regionSig) {
    const int slots = l - int(roots.len);
    const int upper = int(region.size());
    const int largest = start == int(choices.size()) ? 0 : choices[start].size();
    if (upper + slots * static_cast<long long>(largest) < best) return;

    Region& nextRegion = regionBuf[roots.len];
    Cut nextLeaves, nextRoots;
    auto visit = [&](int pos, int nextStart, int remainingMax) {
      const auto& choice = choices[pos];
      if (Lsv_CutContains(roots, choice.root)) return;
      if (!Lsv_CutMerge(leaves, choice.leaves, k, nextLeaves)) return;
      Span cReg = candidateRegion(choice);
      if (leaves.sig & choice.regionSig) {
        for (int leaf : leaves)
          if (containsSorted(cReg.begin(), cReg.end(), leaf)) return;
      }
      if (choice.leaves.sig & regionSig) {
        for (int leaf : choice.leaves)
          if (containsSorted(region.data(), region.data() + region.size(), leaf)) return;
      }

      nextRoots = roots;
      nextRoots.insert_sorted(choice.root);
      nextRegion.clear();
      nextRegion.reserve(region.size() + cReg.size());
      std::set_union(region.begin(), region.end(), cReg.begin(), cReg.end(),
                     std::back_inserter(nextRegion));
      int size = int(nextRegion.size());
      if (size + (slots - 1LL) * remainingMax < best) return;

      extend(nextStart, nextRoots, nextLeaves, nextRegion, regionSig | choice.regionSig);
    };

    // Cover the most constrained exposed fanout edge first.
    {
      Span from{}, to{};
      bool hasExposed = false;
      size_t smallest = 0;
      int source = 0, destination = 0;
      int requiredRoots = 0;
      bool selectedOutput = false;
      const int* regBegin = region.data();
      const int* regEnd = regBegin + region.size();
      const uint64_t regMask = regionSig;

      for (int id : region) {
        if (Lsv_CutContains(roots, id)) continue;
        if (drivesPo[id] && ++requiredRoots > slots) return;
        Abc_Obj_t* fanout;
        int i;
        Abc_ObjForEachFanout(Abc_NtkObj(ntk, id), fanout, i) {
          int fid = fanout->Id;
          if (((regMask >> (static_cast<unsigned>(fid) & 63u)) & 1u) &&
              containsSorted(regBegin, regEnd, fid)) {
            continue;
          }
          if (!slots || !largest) return;
          Span a = rootedSpan(id);
          Span b = Lsv_CutContains(leaves, fid) ? Span{} : coveringSpan(fid);
          const int* firstA = std::lower_bound(a.begin(), a.end(), start);
          const int* firstB = std::lower_bound(b.begin(), b.end(), start);
          const size_t candidates = size_t(a.end() - firstA) + size_t(b.end() - firstB);
          if (!candidates) return;
          const bool isOutput = Abc_ObjIsPo(fanout);
          if (!hasExposed || (isOutput && !selectedOutput) ||
              (isOutput == selectedOutput && candidates < smallest)) {
            hasExposed = true;
            smallest = candidates;
            from = {firstA, size_t(a.end() - firstA)};
            to = {firstB, size_t(b.end() - firstB)};
            source = id;
            destination = fid;
            selectedOutput = isOutput;
          }
        }
      }
      if (hasExposed) {
        if (int(leaves.len) == k && smallest > (1u << k)) {
          std::array<Span, 64> compatible;
          size_t nCompat = 0;
          size_t count = 0;
          for (unsigned mask = 0; mask < (1u << k) && count < smallest; ++mask) {
            const Cut shared = subsetCut(leaves, mask);
            Span bucket = lookupExactChoiceLeaves(shared);
            if (bucket.empty()) continue;
            const int* first = std::lower_bound(bucket.begin(), bucket.end(), start);
            size_t rem = size_t(bucket.end() - first);
            if (!rem) continue;
            compatible[nCompat++] = {first, rem};
            count += rem;
          }
          if (count < smallest) {
            for (size_t cIdx = 0; cIdx < nCompat; ++cIdx) {
              for (int pos : compatible[cIdx]) {
                const auto& choice = choices[pos];
                if (upper + choice.size() + (slots - 1LL) * largest < best) break;
                Span cReg = candidateRegion(choice);
                if (choice.root == source ||
                    (((choice.regionSig >> (static_cast<unsigned>(destination) & 63u)) & 1u) &&
                     containsSorted(cReg.begin(), cReg.end(), destination))) {
                  visit(pos, start, largest);
                }
              }
            }
            return;
          }
        }
        const int* a = from.begin();
        const int* aEnd = from.end();
        const int* b = to.begin();
        const int* bEnd = to.end();
        while (a != aEnd || b != bEnd) {
          int pos = (b == bEnd || (a != aEnd && *a < *b)) ? *a : *b;
          if (upper + choices[pos].size() + (slots - 1LL) * largest < best) break;
          if (a != aEnd && *a == pos) ++a;
          if (b != bEnd && *b == pos) ++b;
          visit(pos, start, largest);
        }
        return;
      }
    }

    if (upper >= best && roots.len > 1) considerMulti(roots, leaves, upper);
    if (!slots || !largest) return;

    ensureSubsetBuckets();
    const int room = k - int(leaves.len);
    for (unsigned mask = 0; mask < (1u << leaves.len); ++mask) {
      Cut shared = subsetCut(leaves, mask);
      for (int n = k; n >= 0; --n) {
        if (int(shared.len) != std::max(0, n - room)) continue;
        Span candidates{};
        if (shared.len == 0) {
          candidates = {bySize[n].data(), bySize[n].size()};
        } else if (shared.len == 1) {
          candidates = oneSpan(n, shared[0]);
        } else if (shared.len == 2) {
          candidates = byPair[n].find(shared[0], shared[1], pairPool);
        } else if (int(shared.len) == n) {
          candidates = byExact[n].find(shared, exactPool);
        } else {
          bool missing = false;
          for (uint8_t i = 0; i < shared.len; ++i) {
            for (uint8_t j = i + 1; j < shared.len; ++j) {
              Span b = byPair[n].find(shared[i], shared[j], pairPool);
              if (b.empty()) {
                missing = true;
                break;
              }
              if (candidates.empty() || b.size() < candidates.size()) candidates = b;
            }
            if (missing) break;
          }
          if (missing) continue;
        }
        if (candidates.empty()) continue;
        for (const int* it = std::lower_bound(candidates.begin(), candidates.end(), start);
             it != candidates.end(); ++it) {
          const auto& choice = choices[*it];
          if (upper + slots * static_cast<long long>(choice.size()) < best) break;
          if (!shared.empty()) {
            uint8_t matched = 0;
            for (int leaf : leaves) {
              if (!Lsv_CutContains(choice.leaves, leaf)) continue;
              if (shared[matched] != leaf) break;
              if (++matched == shared.len) break;
            }
            if (matched != shared.len) continue;
          }
          visit(*it, *it + 1, choice.size());
        }
      }
    }
  }
};

// ---------------------------------------------------------------------------
// Hybrid Incremental Glucose/CaDiCaL Miter
// ---------------------------------------------------------------------------

constexpr int kGlucoseConflictBudget = 20000;

inline uint64_t evalAndWord(Abc_Obj_t* node, uint64_t a, uint64_t b) {
  return (Abc_ObjFaninC0(node) ? ~a : a) & (Abc_ObjFaninC1(node) ? ~b : b);
}

struct NetworkContext {
  Abc_Ntk_t* ntk;
  int maxId;
  int const1Id;
  std::vector<Abc_Obj_t*> topoNodes;
  std::vector<int> piIds;
  std::mt19937_64 rng{0xC0FFEE123456789ULL};
  std::vector<std::vector<int8_t>> witnesses;  // recent PI counterexamples
  size_t nextWitness = 0;

  // Facts about the circuit learned from unreachability proofs: each clause, over
  // literals of node IDs, holds under every PI assignment. Later solvers take them
  // as axioms, so a proof along a repeated structure builds on the previous one.
  std::vector<std::vector<int>> lemmas;

  void remember(const std::vector<int8_t>& piBits) {
    if (witnesses.size() < 256)
      witnesses.push_back(piBits);
    else
      witnesses[nextWitness++ % 256] = piBits;
  }

  explicit NetworkContext(Abc_Ntk_t* network)
      : ntk(network),
        maxId(Abc_NtkObjNumMax(network)),
        const1Id(Abc_AigConst1(network)->Id) {
    Vec_Ptr_t* order = Abc_NtkDfs(ntk, 1);
    Abc_Obj_t* obj;
    int i;
    topoNodes.reserve(Vec_PtrSize(order));
    Vec_PtrForEachEntry(Abc_Obj_t*, order, obj, i) topoNodes.push_back(obj);
    Vec_PtrFree(order);

    Abc_NtkForEachPi(ntk, obj, i) piIds.push_back(obj->Id);
  }

};

// Dual-engine incremental SAT wrapper: Glucose primary (fast incremental CDCL), with a
// lazy CaDiCaL fallback if a hard arithmetic query exceeds Glucose's conflict budget.
class HybridSolver {
 public:
  HybridSolver() : gluco(bmcg_sat_solver_start()) {}
  ~HybridSolver() {
    bmcg_sat_solver_stop(gluco);
    if (cad) ccadical_release(cad);
  }

  int addVar() {
    int v = bmcg_sat_solver_addvar(gluco);
    nVars = v + 1;
    return v;
  }

  void setNVars(int n) {
    bmcg_sat_solver_set_nvars(gluco, n);
    if (n > nVars) nVars = n;
  }

  void freeze(int v) {
    bmcg_sat_solver_var_set_frozen(gluco, v, 1);
  }

  bool addClause(const int* lits, int n) {
    for (int i = 0; i < n; ++i) {
      int lit = lits[i];
      int v = lit >> 1;
      cnfStream.push_back((lit & 1) ? -(v + 1) : (v + 1));
    }
    cnfStream.push_back(0);
    return bmcg_sat_solver_addclause(gluco, const_cast<int*>(lits), n) != 0;
  }

  bool addAnd(int outVar, int v0, int v1, int c0, int c1) {
    int l0[2] = {Abc_Var2Lit(outVar, 1), Abc_Var2Lit(v0, c0)};
    int l1[2] = {Abc_Var2Lit(outVar, 1), Abc_Var2Lit(v1, c1)};
    int l2[3] = {Abc_Var2Lit(outVar, 0), Abc_Var2Lit(v0, !c0), Abc_Var2Lit(v1, !c1)};
    return addClause(l0, 2) && addClause(l1, 2) && addClause(l2, 3);
  }

  // Encode outLit <=> (selLit ? thenLit : elseLit), handling both MUX and XOR/XNOR.
  bool addIte(int outLit, int selLit, int thenLit, int elseLit) {
    int c1[3] = {selLit ^ 1, thenLit ^ 1, outLit};
    int c2[3] = {selLit ^ 1, thenLit, outLit ^ 1};
    int c3[3] = {selLit, elseLit ^ 1, outLit};
    int c4[3] = {selLit, elseLit, outLit ^ 1};
    if (!addClause(c1, 3) || !addClause(c2, 3) || !addClause(c3, 3) || !addClause(c4, 3))
      return false;
    if (thenLit != (elseLit ^ 1)) {
      int c5[3] = {thenLit ^ 1, elseLit ^ 1, outLit};
      int c6[3] = {thenLit, elseLit, outLit ^ 1};
      if (!addClause(c5, 3) || !addClause(c6, 3)) return false;
    }
    return true;
  }

  bool eliminate() {
    return bmcg_sat_solver_eliminate(gluco, 1) != 0;
  }

  // A cheap Glucose-only attempt: 1 (SAT), -1 (UNSAT) or 0 (not settled).
  int solveQuick(const int* lits, int n, int conflicts) {
    if (preferCadical) return 0;
    bmcg_sat_solver_set_conflict_budget(gluco, conflicts);
    lastUsedCadical = false;
    return bmcg_sat_solver_solve(gluco, const_cast<int*>(lits), n);
  }

  // After an UNSAT answer: was this assumption literal part of the proof?
  bool failed(int lit) {
    if (lastUsedCadical)
      return ccadical_failed(cad, (lit & 1) ? -((lit >> 1) + 1) : ((lit >> 1) + 1)) != 0;
    int* core = nullptr;
    const int n = bmcg_sat_solver_final(gluco, &core);
    for (int i = 0; i < n; ++i)
      if ((core[i] >> 1) == (lit >> 1)) return true;
    return false;
  }

  // Returns 1 (SAT), -1 (UNSAT).
  int solve(const int* lits, int n) {
    if (!preferCadical) {
      bmcg_sat_solver_set_conflict_budget(gluco, kGlucoseConflictBudget);
      int res = bmcg_sat_solver_solve(gluco, const_cast<int*>(lits), n);
      if (res != 0) {
        lastUsedCadical = false;
        return res;
      }
      // This cone hit hard arithmetic reasoning; switch to CaDiCaL (with congruence/probing).
      preferCadical = true;
    }
    ensureCadical();
    for (int i = 0; i < n; ++i) {
      int lit = lits[i];
      int v = lit >> 1;
      ccadical_assume(cad, (lit & 1) ? -(v + 1) : (v + 1));
    }
    int res = ccadical_solve(cad);
    lastUsedCadical = true;
    return res == 10 ? 1 : -1;
  }

  int varValue(int v) const {
    if (lastUsedCadical) return ccadical_val(cad, v + 1) > 0 ? 1 : 0;
    return bmcg_sat_solver_read_cex_varvalue(gluco, v);
  }

 private:
  void ensureCadical() {
    if (cad) return;
    cad = ccadical_init();
    ccadical_reserve(cad, nVars);
    for (int lit : cnfStream) ccadical_add(cad, lit);
  }

  bmcg_sat_solver* gluco;
  CCaDiCaL* cad = nullptr;
  int nVars = 0;
  bool preferCadical = false;
  bool lastUsedCadical = false;
  std::vector<int> cnfStream;
};

// Adds a node-level lemma if all of its nodes have a variable in this CNF.
void addLemma(HybridSolver& sat, const std::vector<int>& lemma,
              const std::vector<int>& varOf) {
  int lits[8];
  int n = 0;
  for (int lit : lemma) {
    const int var = varOf[lit >> 1];
    if (var < 0) return;
    lits[n++] = Abc_Var2Lit(var, lit & 1);
  }
  sat.addClause(lits, n);
}

// Detects 3-AND MUX / XOR / XNOR supergate: `~node = (sel & t) | (~sel & e)`.
struct IteMatch {
  bool matched = false;
  int selLit = 0;
  int thenLit = 0;
  int elseLit = 0;
  int child0 = 0;
  int child1 = 0;
};

inline IteMatch matchIteSupergate(Abc_Ntk_t* ntk, Abc_Obj_t* node,
                                  const std::vector<int>& useCount,
                                  const std::vector<uint8_t>& blocked) {
  if (!Abc_ObjFaninC0(node) || !Abc_ObjFaninC1(node)) return {};
  Abc_Obj_t* a = Abc_ObjFanin0(node);
  Abc_Obj_t* b = Abc_ObjFanin1(node);
  if (!Abc_ObjIsNode(a) || !Abc_ObjIsNode(b) || a == b) return {};
  int ida = a->Id, idb = b->Id;
  if (useCount[ida] != 1 || useCount[idb] != 1 || blocked[ida] || blocked[idb]) return {};

  int aLits[2] = {Abc_Var2Lit(Abc_ObjFaninId0(a), Abc_ObjFaninC0(a)),
                  Abc_Var2Lit(Abc_ObjFaninId1(a), Abc_ObjFaninC1(a))};
  int bLits[2] = {Abc_Var2Lit(Abc_ObjFaninId0(b), Abc_ObjFaninC0(b)),
                  Abc_Var2Lit(Abc_ObjFaninId1(b), Abc_ObjFaninC1(b))};
  for (int p = 0; p < 2; ++p) {
    for (int q = 0; q < 2; ++q) {
      if (aLits[p] == (bLits[q] ^ 1)) {
        return {true, aLits[p], aLits[1 - p], bLits[1 - q], ida, idb};
      }
    }
  }
  return {};
}

// Lightweight single-copy TFI solver for checking SDC (`exists x: U(x) = u`)
// and returning a PI witness for rare leaf minterms `u`.
//
// Only gates fewer than `depth` levels below a leaf are encoded; deeper signals are
// left free. That over-approximates the reachable leaf values, so UNSAT is already a
// proof of unreachability, while SAT is exact only if nothing was cut off (`full()`).
class LeafConeSolver {
 public:
  LeafConeSolver(NetworkContext& ctx, const std::set<Cut>& boundaries, int depth)
      : ctx(ctx), varOf(ctx.maxId, -1) {
    std::vector<uint8_t> needed(ctx.maxId, 0), blocked(ctx.maxId, 0), encoded(ctx.maxId, 0);
    std::vector<int> budget(ctx.maxId, 0);
    for (const auto& leaves : boundaries) {
      for (int leaf : leaves) {
        needed[leaf] = 1;
        blocked[leaf] = 1;
        budget[leaf] = depth;
      }
    }
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!needed[id]) continue;
      if (budget[id] <= 0) {
        complete = false;
        continue;
      }
      encoded[id] = 1;
      for (int fanin : {Abc_ObjFaninId0(node), Abc_ObjFaninId1(node)}) {
        needed[fanin] = 1;
        budget[fanin] = std::max(budget[fanin], budget[id] - 1);
      }
    }
    std::vector<int> useCount(ctx.maxId, 0);
    for (Abc_Obj_t* node : ctx.topoNodes) {
      if (!encoded[node->Id]) continue;
      ++useCount[Abc_ObjFaninId0(node)];
      ++useCount[Abc_ObjFaninId1(node)];
    }
    for (const auto& lemma : ctx.lemmas)
      for (int lit : lemma) blocked[lit >> 1] = 1;
    std::vector<uint8_t> skipped(ctx.maxId, 0);
    std::vector<IteMatch> ite(ctx.topoNodes.size());
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!encoded[id] || skipped[id]) continue;
      IteMatch m = matchIteSupergate(ctx.ntk, node, useCount, blocked);
      if (m.matched && encoded[m.child0] && encoded[m.child1]) {
        ite[idx] = m;
        skipped[m.child0] = skipped[m.child1] = 1;
      }
    }

    int nextVar = 0;
    varOf[ctx.const1Id] = nextVar++;
    for (int pi : ctx.piIds) {
      if (needed[pi]) {
        varOf[pi] = nextVar++;
      }
    }
    for (size_t idx = 0; idx < ctx.topoNodes.size(); ++idx) {
      int id = ctx.topoNodes[idx]->Id;
      if (needed[id] && !skipped[id]) varOf[id] = nextVar++;
    }
    sat.setNVars(nextVar);
    int one = Abc_Var2Lit(varOf[ctx.const1Id], 0);
    sat.addClause(&one, 1);

    for (size_t idx = 0; idx < ctx.topoNodes.size(); ++idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!encoded[id] || skipped[id]) continue;
      if (ite[idx].matched) {
        const auto& m = ite[idx];
        auto mapLit = [&](int origLit) {
          return Abc_Var2Lit(varOf[origLit >> 1], origLit & 1);
        };
        sat.addIte(Abc_Var2Lit(varOf[id], 1),
                   mapLit(m.selLit), mapLit(m.thenLit), mapLit(m.elseLit));
      } else {
        sat.addAnd(varOf[id], varOf[Abc_ObjFaninId0(node)], varOf[Abc_ObjFaninId1(node)],
                   Abc_ObjFaninC0(node), Abc_ObjFaninC1(node));
      }
    }
    for (const auto& lemma : ctx.lemmas) addLemma(sat, lemma, varOf);
    for (const auto& leaves : boundaries)
      for (int leaf : leaves) sat.freeze(varOf[leaf]);
    ok = sat.eliminate();
  }

  bool full() const { return complete; }
  // Bits of `u` that the last unreachability proof depended on.
  unsigned core() const { return coreMask; }

  // Returns false if `U(x) = u` is UNSAT (SDC!). If SAT and `full()`, fills `witness`
  // per PI with 0/1 for PIs in the cone and -1 for PIs that do not matter.
  bool findWitness(const Cut& leaves, int u, std::vector<int8_t>& witness) {
    if (!ok) return false;
    int lits[6];
    for (uint8_t i = 0; i < leaves.len; ++i) {
      int bit = (u >> (leaves.len - 1 - i)) & 1;
      lits[i] = Abc_Var2Lit(varOf[leaves[i]], !bit);
    }
    if (sat.solve(lits, int(leaves.len)) != 1) {
      coreMask = 0;
      for (uint8_t i = 0; i < leaves.len; ++i)
        if (sat.failed(lits[i])) coreMask |= 1u << (leaves.len - 1 - i);
      return false;
    }
    if (!complete) return true;  // possibly spurious: the caller must look deeper

    witness.assign(ctx.piIds.size(), -1);
    for (size_t p = 0; p < ctx.piIds.size(); ++p) {
      const int v = varOf[ctx.piIds[p]];
      if (v >= 0) witness[p] = int8_t(sat.varValue(v));
    }
    return true;
  }

 private:
  NetworkContext& ctx;
  HybridSolver sat;
  std::vector<int> varOf;
  bool ok = true;
  bool complete = true;
  unsigned coreMask = 0;
};

// Unreachability proofs are usually local, while the full cone of a deep leaf can
// be intractable. Ask increasingly deep cones and stop at the first proof.
class ReachChecker {
 public:
  ReachChecker(NetworkContext& ctx, const std::set<Cut>& boundaries)
      : ctx(ctx), boundaries(boundaries) {}

  // Returns false if no PI assignment produces `u`; otherwise fills `witness`.
  bool check(const Cut& leaves, int u, std::vector<int8_t>& witness) {
    // An earlier proof that used only some leaves also covers every `u` agreeing on them.
    std::vector<std::pair<unsigned, unsigned>>& known = cubes[leaves];
    for (const auto& cube : known)
      if ((unsigned(u) & cube.first) == cube.second) return false;
    static constexpr int kDepths[] = {8, 32, 128, 512, 1 << 30};
    for (int i = 0;; ++i) {
      if (!solvers[i]) solvers[i] = std::make_unique<LeafConeSolver>(ctx, boundaries, kDepths[i]);
      if (!solvers[i]->findWitness(leaves, u, witness)) {
        const unsigned core = solvers[i]->core();
        known.push_back({core, unsigned(u) & core});
        std::vector<int> lemma;
        for (uint8_t b = 0; b < leaves.len; ++b) {
          const int shift = leaves.len - 1 - b;
          if ((core >> shift) & 1u)
            lemma.push_back(Abc_Var2Lit(leaves[b], (u >> shift) & 1));
        }
        ctx.lemmas.push_back(std::move(lemma));
        return false;
      }
      if (solvers[i]->full()) return true;
    }
  }

 private:
  NetworkContext& ctx;
  const std::set<Cut>& boundaries;
  std::array<std::unique_ptr<LeafConeSolver>, 5> solvers;
  std::map<Cut, std::vector<std::pair<unsigned, unsigned>>> cubes;  // (mask, value)
};

// ---------------------------------------------------------------------------
// Block-parallel random simulation of one miter, used before any SAT search
// ---------------------------------------------------------------------------

constexpr int kBlockWords = 8;  // 512 patterns per pass
constexpr int kSimPatience = 16;  // give up after this many passes without progress
constexpr int64_t kLongSimWork = int64_t(1) << 29;  // gate evaluations without progress
constexpr int kQuickConflicts = 2000;
typedef uint64_t SimLanes __attribute__((vector_size(kBlockWords * sizeof(uint64_t))));
// std::vector drops attributes on a bare vector typedef, so wrap it to keep the
// alignment that the vectorized kernel relies on.
struct alignas(kBlockWords * sizeof(uint64_t)) SimBlock {
  SimLanes lanes;
};

struct SimOp {
  int out, in0, in1;
  uint64_t c0, c1;
};

#if defined(__x86_64__) && defined(__GNUC__) && !defined(__clang__)
__attribute__((target_clones("avx2", "default")))
#endif
void runSimOps(const SimOp* ops, size_t n, SimBlock* v) {
  for (size_t i = 0; i < n; ++i) {
    const SimOp& op = ops[i];
    v[op.out].lanes = (v[op.in0].lanes ^ op.c0) & (v[op.in1].lanes ^ op.c1);
  }
}

class DeepSim {
 public:
  DeepSim(NetworkContext& ctx, const Cut& roots, const std::set<Cut>& boundaries,
          const std::vector<Abc_Obj_t*>& forcedGates, const std::vector<int>& drivers)
      : ctx(ctx), roots(roots), baseSlot(ctx.maxId, -1) {
    std::vector<uint8_t> needed(ctx.maxId, 0);
    for (const auto& leaves : boundaries)
      for (int leaf : leaves) needed[leaf] = 1;
    for (int d : drivers) needed[d] = 1;
    for (Abc_Obj_t* node : forcedGates)
      needed[Abc_ObjFaninId0(node)] = needed[Abc_ObjFaninId1(node)] = 1;
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      if (needed[node->Id])
        needed[Abc_ObjFaninId0(node)] = needed[Abc_ObjFaninId1(node)] = 1;
    }
    int n = 0;
    baseSlot[ctx.const1Id] = n++;
    for (int pi : ctx.piIds)
      if (needed[pi]) {
        baseSlot[pi] = n++;
        pis.push_back(baseSlot[pi]);
      }
    for (size_t p = 0; p < ctx.piIds.size(); ++p)
      if (needed[ctx.piIds[p]]) piIndex.push_back(int(p));
    auto makeOp = [](Abc_Obj_t* node, int out, int in0, int in1) {
      return SimOp{out, in0, in1, Abc_ObjFaninC0(node) ? ~uint64_t(0) : 0,
                   Abc_ObjFaninC1(node) ? ~uint64_t(0) : 0};
    };
    for (Abc_Obj_t* node : ctx.topoNodes) {
      if (!needed[node->Id]) continue;
      baseSlot[node->Id] = n++;
      baseOps.push_back(makeOp(node, baseSlot[node->Id], baseSlot[Abc_ObjFaninId0(node)],
                               baseSlot[Abc_ObjFaninId1(node)]));
    }
    std::vector<int> forcedSlot = baseSlot;
    for (int r : roots) {
      forcedSlot[r] = n++;
      rootSlots.push_back(forcedSlot[r]);
    }
    for (Abc_Obj_t* node : forcedGates) {
      forcedSlot[node->Id] = n++;
      forcedOps.push_back(makeOp(node, forcedSlot[node->Id],
                                 forcedSlot[Abc_ObjFaninId0(node)],
                                 forcedSlot[Abc_ObjFaninId1(node)]));
    }
    for (int d : drivers) observed.push_back({baseSlot[d], forcedSlot[d]});
    values.resize(n);
  }

  // Looks for PI assignments that rule out a still-open root value `c` for some
  // leaf value `u`. Every hit is a concrete counterexample, so it is exact.
  void refute(const Cut& leaves, unsigned all, const std::array<int, 64>& orig,
              std::array<unsigned, 64>& rejected, uint64_t& seenU, bool thorough) {
    const int64_t passCost =
        int64_t(kBlockWords) * int64_t(baseOps.size() + 2 * forcedOps.size() + 1);
    const int patience =
        thorough ? int(std::max<int64_t>(4 * kSimPatience, kLongSimWork / passCost))
                 : kSimPatience;
    for (int stale = 0; stale < patience; ++stale) {
      randomize();
      const int progress = pass(leaves, all, orig, rejected, seenU);
      if (progress < 0) return;
      if (progress > 0) stale = -1;
    }
  }

  // One pass around a concrete assignment: PIs with value -1 are random, the others
  // keep the given value, except for a few flipped lanes if `mutate` is set.
  void probe(const Cut& leaves, unsigned all, const std::array<int, 64>& orig,
             std::array<unsigned, 64>& rejected, uint64_t& seenU,
             const std::vector<int8_t>& witness, bool mutate) {
    values[baseSlot[ctx.const1Id]].lanes = SimLanes{} ^ ~uint64_t(0);
    for (size_t p = 0; p < pis.size(); ++p) {
      const int8_t bit = witness[piIndex[p]];
      SimLanes b;
      for (int w = 0; w < kBlockWords; ++w) {
        if (bit < 0) {
          b[w] = ctx.rng();
          continue;
        }
        uint64_t flip = 0;
        if (mutate) {
          flip = ctx.rng() & ctx.rng();
          for (int extra = 0; extra < w; ++extra) flip &= ctx.rng();
          if (w == 0) flip &= ~uint64_t(1);  // keep the witness itself in one lane
        }
        b[w] = (bit ? ~uint64_t(0) : uint64_t(0)) ^ flip;
      }
      values[pis[p]].lanes = b;
    }
    pass(leaves, all, orig, rejected, seenU);
  }

 private:
  // Simulates the current PI block. Returns -1 once nothing is left to refute,
  // 1 if something new was learned and 0 otherwise.
  int pass(const Cut& leaves, unsigned all, const std::array<int, 64>& orig,
           std::array<unsigned, 64>& rejected, uint64_t& seenU) {
    const int nU = 1 << leaves.len;
    unsigned wanted = 0;
    uint64_t openU = 0;
    for (int u = 0; u < nU; ++u) {
      const unsigned open = all & ~rejected[u] & ~(1u << orig[u]);
      if (!open) continue;
      wanted |= open;
      openU |= uint64_t(1) << u;
    }
    if (!wanted) return -1;

    int progress = 0;
    std::array<SimBlock, 64> match;
    runSimOps(baseOps.data(), baseOps.size(), values.data());
    for (int u = 0; u < nU; ++u) {
      if (!((openU >> u) & 1u)) continue;
      SimLanes m = values[baseSlot[ctx.const1Id]].lanes;
      for (uint8_t i = 0; i < leaves.len; ++i) {
        const bool bit = (u >> (leaves.len - 1 - i)) & 1;
        m &= values[baseSlot[leaves[i]]].lanes ^ (bit ? uint64_t(0) : ~uint64_t(0));
      }
      match[u].lanes = m;
      if (!((seenU >> u) & 1u) && any(match[u])) {
        seenU |= uint64_t(1) << u;
        progress = 1;
      }
    }
    for (unsigned rest = wanted; rest; rest &= rest - 1) {
      const int c = __builtin_ctz(rest);
      bool useful = false;
      for (int u = 0; u < nU && !useful; ++u)
        useful = ((openU >> u) & 1u) && !((rejected[u] >> c) & 1u) && c != orig[u] &&
                 any(match[u]);
      if (!useful) continue;
      for (uint8_t i = 0; i < roots.len; ++i) {
        const bool bit = (c >> (roots.len - 1 - i)) & 1;
        values[rootSlots[i]].lanes = SimLanes{} ^ (bit ? ~uint64_t(0) : uint64_t(0));
      }
      runSimOps(forcedOps.data(), forcedOps.size(), values.data());
      SimLanes diff{};
      for (const auto& o : observed)
        diff |= values[o.first].lanes ^ values[o.second].lanes;
      for (int u = 0; u < nU; ++u) {
        if (!((openU >> u) & 1u) || ((rejected[u] >> c) & 1u) || c == orig[u]) continue;
        if (!any({diff & match[u].lanes})) continue;
        rejected[u] |= 1u << c;
        progress = 1;
      }
    }
    return progress;
  }

  static bool any(const SimBlock& b) {
    uint64_t acc = 0;
    for (int w = 0; w < kBlockWords; ++w) acc |= b.lanes[w];
    return acc != 0;
  }

  // Uniform, sparse and dense words to reach corners; once counterexamples exist,
  // half of the words mutate them, since rare observability tends to cluster.
  void randomize() {
    values[baseSlot[ctx.const1Id]].lanes = SimLanes{} ^ ~uint64_t(0);
    const std::vector<int8_t>* seed[kBlockWords] = {};
    if (!ctx.witnesses.empty())
      for (int w = kBlockWords / 2; w < kBlockWords; ++w)
        seed[w] = &ctx.witnesses[ctx.rng() % ctx.witnesses.size()];
    for (size_t p = 0; p < pis.size(); ++p) {
      SimLanes b;
      for (int w = 0; w < kBlockWords; ++w) b[w] = ctx.rng();
      b[2] &= ctx.rng();
      b[3] |= ctx.rng();
      if (seed[4]) {
        for (int w = kBlockWords / 2; w < kBlockWords; ++w) {
          // Flip rates of 1/2^2 down to 1/2^5 around the seed.
          uint64_t flip = b[w] & ctx.rng();
          for (int extra = 4; extra < w; ++extra) flip &= ctx.rng();
          b[w] = ((*seed[w])[piIndex[p]] > 0 ? ~uint64_t(0) : 0) ^ flip;
        }
      } else {
        b[6] &= ctx.rng() & ctx.rng();
        b[7] |= ctx.rng() | ctx.rng();
      }
      values[pis[p]].lanes = b;
    }
  }

  NetworkContext& ctx;
  Cut roots;
  std::vector<int> baseSlot, pis, piIndex, rootSlots;
  std::vector<SimOp> baseOps, forcedOps;
  std::vector<std::pair<int, int>> observed;
  std::vector<SimBlock> values;
};

class Miter {
 public:
  Miter(NetworkContext& ctx, const Cut& roots, const std::set<Cut>& boundaries)
      : ctx(ctx), roots(roots) {
    // 1. Identify exact TFO of `roots` (without propagating through `roots` as gates).
    std::vector<uint8_t> affected(ctx.maxId, 0);
    for (int r : roots) affected[r] = 1;
    for (Abc_Obj_t* node : ctx.topoNodes) {
      int id = node->Id;
      if (Lsv_CutContains(roots, id)) continue;
      if (affected[Abc_ObjFaninId0(node)] || affected[Abc_ObjFaninId1(node)])
        affected[id] = 1;
    }

    // Collect deduplicated affected PO drivers.
    Abc_Obj_t* po;
    int i;
    std::vector<uint8_t> isObsDriver(ctx.maxId, 0);
    Abc_NtkForEachPo(ctx.ntk, po, i) {
      int d = Abc_ObjFaninId0(po);
      if (affected[d] && !isObsDriver[d]) {
        isObsDriver[d] = 1;
        observedDrivers.push_back(d);
      }
    }
    if (observedDrivers.empty()) {
      observable = false;
      return;
    }

    // Prune `affected` backward from `observedDrivers` (stopping at `roots`) so
    // forced gates that only feed another root in `roots` are excluded.
    inForcedCone.assign(ctx.maxId, 0);
    for (int d : observedDrivers) inForcedCone[d] = 1;
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!inForcedCone[id] || Lsv_CutContains(roots, id)) continue;
      int a = Abc_ObjFaninId0(node), b = Abc_ObjFaninId1(node);
      if (affected[a]) inForcedCone[a] = 1;
      if (affected[b]) inForcedCone[b] = 1;
    }
    for (Abc_Obj_t* node : ctx.topoNodes) {
      int id = node->Id;
      if (inForcedCone[id] && !Lsv_CutContains(roots, id))
        simulationGates.push_back(node);
    }

  }

  std::vector<unsigned> compute(const Cut& leaves) {
    const int nLeaves = int(leaves.len);
    const int nU = 1 << nLeaves;
    const int nc = 1 << roots.len;
    const unsigned all = (1u << nc) - 1u;
    if (!observable) return std::vector<unsigned>(nU, all);

    // Truth tables of each root over `leaves` (exact K2 functions).
    std::array<uint64_t, 4> rootWords{};
    computeRootTruthTables(leaves, rootWords);

    std::array<unsigned, 64> rejected{};
    uint64_t seenU = 0;

    std::array<int, 64> origForU{};
    for (int u = 0; u < nU; ++u) {
      int orig = 0;
      for (uint8_t r = 0; r < roots.len; ++r)
        orig = (orig << 1) | int((rootWords[r] >> u) & 1u);
      origForU[u] = orig;
    }

    // Stage 1: wide random simulation resolves most observable (u, c) pairs.
    if (!deepSim)
      deepSim = std::make_unique<DeepSim>(ctx, roots, *boundariesPtr, simulationGates,
                                          observedDrivers);
    deepSim->refute(leaves, all, origForU, rejected, seenU, false);
    bool escalated = false;

    std::vector<unsigned> masks(nU, 0);
    for (int u = 0; u < nU; ++u) {
      const int orig = origForU[u];
      unsigned mask = all & ~rejected[u];
      if (mask == (1u << orig)) {
        masks[u] = mask;
        continue;
      }

      // Stage 2: If `u` was never seen in simulation, check SDC on single-copy TFI(U)!
      if (!((seenU >> u) & 1u)) {
        if (!reach) reach = std::make_unique<ReachChecker>(ctx, *boundariesPtr);
        if (!reach->check(leaves, u, witness)) {
          // `u` is an unreachable SDC -> A(u) = B^m!
          masks[u] = all;
          continue;
        }
        // Other leaf cones are fixed, the remaining PIs are random in every lane.
        deepSim->probe(leaves, all, origForU, rejected, seenU, witness, false);
        mask = all & ~rejected[u];
        if (mask == (1u << orig)) {
          masks[u] = mask;
          continue;
        }
      }

      // Stage 3: Exact D-chain miter SAT with direct unit assumptions per surviving `c`.
      if (!satBuilt) {
        buildSatMiter(*boundariesPtr);
        if (!observable) {
          for (int rem = u; rem < nU; ++rem) masks[rem] = all;
          return masks;
        }
      }

      unsigned candidates = mask & ~(1u << orig);
      int assumptions[18];
      int baseN = 0;
      for (uint8_t i = 0; i < leaves.len; ++i) {
        int bit = (u >> (leaves.len - 1 - i)) & 1;
        assumptions[baseN++] = Abc_Var2Lit(varOf[leaves[i]], !bit);
      }
      for (uint8_t i = 0; i < roots.len; ++i) {
        int bit = (orig >> (roots.len - 1 - i)) & 1;
        assumptions[baseN++] = Abc_Var2Lit(varOf[roots[i]], !bit);
      }

      while (candidates) {
        int c = __builtin_ctz(candidates);
        int nAssump = baseN;
        for (uint8_t i = 0; i < roots.len; ++i) {
          int origBit = (orig >> (roots.len - 1 - i)) & 1;
          int cBit = (c >> (roots.len - 1 - i)) & 1;
          assumptions[nAssump++] = Abc_Var2Lit(forcedVar[roots[i]], !cBit);
          assumptions[nAssump++] = Abc_Var2Lit(diffVar[roots[i]], !(origBit ^ cBit));
        }

        int answer = sat->solveQuick(assumptions, nAssump, kQuickConflicts);
        if (answer == 0) {
          // Hard for SAT: rarely observable differences are often far cheaper to hit
          // with many more random patterns, so try that once before searching.
          if (!escalated) {
            escalated = true;
            deepSim->refute(leaves, all, origForU, rejected, seenU, true);
            mask &= ~rejected[u];
            candidates &= ~rejected[u];
            if (!((candidates >> c) & 1u)) continue;
          }
          answer = sat->solve(assumptions, nAssump);
        }
        if (answer == 1) {
          mask &= ~(1u << c);
          candidates &= ~(1u << c);

          // Reuse the counterexample: its neighbours often refute further values.
          witness.assign(ctx.piIds.size(), -1);
          for (size_t p = 0; p < ctx.piIds.size(); ++p) {
            const int v = varOf[ctx.piIds[p]];
            if (v >= 0) witness[p] = int8_t(sat->varValue(v));
          }
          ctx.remember(witness);
          deepSim->probe(leaves, all, origForU, rejected, seenU, witness, true);
          mask &= ~rejected[u];
          candidates &= ~rejected[u];
        } else {
          // UNSAT: c is genuinely unobservable under U(x) = u -> keep bit c in mask!
          candidates &= ~(1u << c);
        }
      }
      masks[u] = mask;
    }
    return masks;
  }

  void setContextBoundaries(const std::set<Cut>* bPtr) { boundariesPtr = bPtr; }

 private:
  void computeRootTruthTables(const Cut& leaves, std::array<uint64_t, 4>& outWords) const {
    static constexpr uint64_t kVarMasks[6] = {
        0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
    Abc_NtkIncrementTravId(ctx.ntk);
    if (ttBuf.size() < size_t(ctx.maxId)) ttBuf.resize(ctx.maxId, 0);

    Abc_Obj_t* c1 = Abc_AigConst1(ctx.ntk);
    ttBuf[c1->Id] = ~uint64_t(0);
    Abc_NodeSetTravIdCurrent(c1);
    for (uint8_t i = 0; i < leaves.len; ++i) {
      Abc_Obj_t* leafObj = Abc_NtkObj(ctx.ntk, leaves[i]);
      ttBuf[leaves[i]] = kVarMasks[leaves.len - 1 - i];
      Abc_NodeSetTravIdCurrent(leafObj);
    }
    for (uint8_t i = 0; i < roots.len; ++i)
      outWords[i] = evalTruthRec(Abc_NtkObj(ctx.ntk, roots[i]));
  }

  uint64_t evalTruthRec(Abc_Obj_t* obj) const {
    if (Abc_NodeIsTravIdCurrent(obj)) return ttBuf[obj->Id];
    uint64_t a = evalTruthRec(Abc_ObjFanin0(obj));
    uint64_t b = evalTruthRec(Abc_ObjFanin1(obj));
    uint64_t res = evalAndWord(obj, a, b);
    ttBuf[obj->Id] = res;
    Abc_NodeSetTravIdCurrent(obj);
    return res;
  }

  void buildSatMiter(const std::set<Cut>& boundaries) {
    satBuilt = true;
    sat = std::make_unique<HybridSolver>();
    varOf.assign(ctx.maxId, -1);
    forcedVar.assign(ctx.maxId, -1);
    diffVar.assign(ctx.maxId, -1);

    // Mark nodes needed in copy C: leaves, observedDrivers, roots, and fanins of forcedGates,
    // without recursing backward through `roots` (since roots are fixed by unit assumptions).
    std::vector<uint8_t> neededC(ctx.maxId, 0), blockedC(ctx.maxId, 0);
    for (int r : roots) {
      neededC[r] = 1;
      blockedC[r] = 1;
    }
    for (const auto& bLeaves : boundaries) {
      for (int leaf : bLeaves) {
        neededC[leaf] = 1;
        blockedC[leaf] = 1;
      }
    }
    for (int d : observedDrivers) {
      neededC[d] = 1;
      blockedC[d] = 1;
    }
    for (Abc_Obj_t* node : simulationGates) {
      neededC[node->Id] = 1;
      blockedC[node->Id] = 1;
      neededC[Abc_ObjFaninId0(node)] = 1;
      neededC[Abc_ObjFaninId1(node)] = 1;
      blockedC[Abc_ObjFaninId0(node)] = 1;
      blockedC[Abc_ObjFaninId1(node)] = 1;
    }
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (neededC[id] && !Lsv_CutContains(roots, id)) {
        neededC[Abc_ObjFaninId0(node)] = 1;
        neededC[Abc_ObjFaninId1(node)] = 1;
      }
    }

    for (const auto& lemma : ctx.lemmas)
      for (int lit : lemma) blockedC[lit >> 1] = 1;

    // Collapse MUX/XOR supergates in the pure-C background cone!
    std::vector<int> useCountC(ctx.maxId, 0);
    for (Abc_Obj_t* node : ctx.topoNodes) {
      int id = node->Id;
      if (!neededC[id] || Lsv_CutContains(roots, id)) continue;
      ++useCountC[Abc_ObjFaninId0(node)];
      ++useCountC[Abc_ObjFaninId1(node)];
    }
    std::vector<uint8_t> skippedC(ctx.maxId, 0);
    std::vector<IteMatch> iteC(ctx.topoNodes.size());
    for (int idx = int(ctx.topoNodes.size()) - 1; idx >= 0; --idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!neededC[id] || skippedC[id] || Lsv_CutContains(roots, id)) continue;
      IteMatch m = matchIteSupergate(ctx.ntk, node, useCountC, blockedC);
      if (m.matched) {
        iteC[idx] = m;
        skippedC[m.child0] = skippedC[m.child1] = 1;
      }
    }

    int nextVar = 0;
    varOf[ctx.const1Id] = nextVar++;
    forcedVar[ctx.const1Id] = varOf[ctx.const1Id];

    for (int pi : ctx.piIds) {
      if (neededC[pi]) {
        varOf[pi] = nextVar++;
        forcedVar[pi] = varOf[pi];
      }
    }
    for (size_t idx = 0; idx < ctx.topoNodes.size(); ++idx) {
      int id = ctx.topoNodes[idx]->Id;
      if (neededC[id] && !skippedC[id]) {
        varOf[id] = nextVar++;
        forcedVar[id] = varOf[id];
      }
    }
    for (int r : roots) {
      forcedVar[r] = nextVar++;
      diffVar[r] = nextVar++;
    }
    for (Abc_Obj_t* node : simulationGates) {
      forcedVar[node->Id] = nextVar++;
      diffVar[node->Id] = nextVar++;
    }

    sat->setNVars(nextVar);
    int one = Abc_Var2Lit(varOf[ctx.const1Id], 0);
    sat->addClause(&one, 1);

    // Roots are free in copy C (assumed per query), so lemmas stay valid there only
    // because every assumed root value is the true one.
    for (const auto& lemma : ctx.lemmas) addLemma(*sat, lemma, varOf);

    auto addXorDiff = [&](int vOrig, int vForced, int vDiff) {
      for (int a = 0; a < 2; ++a) {
        for (int b = 0; b < 2; ++b) {
          int cl[3] = {Abc_Var2Lit(vOrig, a), Abc_Var2Lit(vForced, b),
                       Abc_Var2Lit(vDiff, !(a ^ b))};
          sat->addClause(cl, 3);
        }
      }
    };

    for (int r : roots) addXorDiff(varOf[r], forcedVar[r], diffVar[r]);

    // Emit copy-C clauses.
    for (size_t idx = 0; idx < ctx.topoNodes.size(); ++idx) {
      Abc_Obj_t* node = ctx.topoNodes[idx];
      int id = node->Id;
      if (!neededC[id] || skippedC[id] || Lsv_CutContains(roots, id)) continue;
      if (iteC[idx].matched) {
        const auto& m = iteC[idx];
        auto mapLit = [&](int origLit) {
          return Abc_Var2Lit(varOf[origLit >> 1], origLit & 1);
        };
        sat->addIte(Abc_Var2Lit(varOf[id], 1),
                    mapLit(m.selLit), mapLit(m.thenLit), mapLit(m.elseLit));
      } else {
        sat->addAnd(varOf[id], varOf[Abc_ObjFaninId0(node)], varOf[Abc_ObjFaninId1(node)],
                    Abc_ObjFaninC0(node), Abc_ObjFaninC1(node));
      }
    }

    // Emit copy-C' (`forced`) gates + Larrabee D-chain sensitization clauses!
    for (Abc_Obj_t* node : simulationGates) {
      int id = node->Id;
      int a = Abc_ObjFaninId0(node), b = Abc_ObjFaninId1(node);
      int ca = Abc_ObjFaninC0(node), cb = Abc_ObjFaninC1(node);
      sat->addAnd(forcedVar[id], forcedVar[a], forcedVar[b], ca, cb);
      addXorDiff(varOf[id], forcedVar[id], diffVar[id]);

      const bool fa = (forcedVar[a] != varOf[a]);
      const bool fb = (forcedVar[b] != varOf[b]);
      const int dNot = Abc_Var2Lit(diffVar[id], 1);
      const int lit0 = Abc_Var2Lit(varOf[a], ca);
      const int lit1 = Abc_Var2Lit(varOf[b], cb);
      if (fa && !fb) {
        int c1[2] = {dNot, Abc_Var2Lit(diffVar[a], 0)};
        int c2[2] = {dNot, lit1};
        int c3[3] = {Abc_Var2Lit(diffVar[id], 0), lit1 ^ 1, Abc_Var2Lit(diffVar[a], 1)};
        sat->addClause(c1, 2);
        sat->addClause(c2, 2);
        sat->addClause(c3, 3);
      } else if (!fa && fb) {
        int c1[2] = {dNot, Abc_Var2Lit(diffVar[b], 0)};
        int c2[2] = {dNot, lit0};
        int c3[3] = {Abc_Var2Lit(diffVar[id], 0), lit0 ^ 1, Abc_Var2Lit(diffVar[b], 1)};
        sat->addClause(c1, 2);
        sat->addClause(c2, 2);
        sat->addClause(c3, 3);
      } else {
        int c1[3] = {dNot, Abc_Var2Lit(diffVar[a], 0), Abc_Var2Lit(diffVar[b], 0)};
        int c2[3] = {dNot, lit0, Abc_Var2Lit(forcedVar[a], ca)};
        int c3[3] = {dNot, lit1, Abc_Var2Lit(forcedVar[b], cb)};
        sat->addClause(c1, 3);
        sat->addClause(c2, 3);
        sat->addClause(c3, 3);
      }
    }

    std::vector<int> poDiffLits;
    poDiffLits.reserve(observedDrivers.size());
    for (int d : observedDrivers) poDiffLits.push_back(Abc_Var2Lit(diffVar[d], 0));
    if (!sat->addClause(poDiffLits.data(), int(poDiffLits.size()))) {
      observable = false;
      return;
    }
  }

  NetworkContext& ctx;
  Cut roots;
  const std::set<Cut>* boundariesPtr = nullptr;
  std::vector<uint8_t> inForcedCone;
  std::vector<Abc_Obj_t*> simulationGates;
  std::vector<int> observedDrivers;
  mutable std::vector<uint64_t> ttBuf;
  std::vector<int8_t> witness;

  std::unique_ptr<ReachChecker> reach;
  std::unique_ptr<DeepSim> deepSim;
  std::unique_ptr<HybridSolver> sat;
  std::vector<int> varOf, forcedVar, diffVar;
  bool satBuilt = false;
  bool observable = true;
};

Region cutRegion(Abc_Ntk_t* ntk, const Cut& roots, const Cut& leaves) {
  Region region, stack(roots.begin(), roots.end());
  Abc_NtkIncrementTravId(ntk);
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (Lsv_CutContains(leaves, id)) continue;
    auto* node = Abc_NtkObj(ntk, id);
    if (!Abc_ObjIsNode(node) || Abc_NodeIsTravIdCurrent(node)) continue;
    Abc_NodeSetTravIdCurrent(node);
    region.push_back(id);
    stack.push_back(Abc_ObjFaninId0(node));
    stack.push_back(Abc_ObjFaninId1(node));
  }
  std::sort(region.begin(), region.end());
  return region;
}

struct FlexResult {
  Cut roots;
  std::vector<unsigned> masks;
};

void printFlex(const Cut& roots, const Cut& leaves, const FlexResult& result) {
  for (uint8_t i = 0; i < roots.len; ++i) Abc_Print(1, "%s%d", i ? " " : "", roots[i]);
  Abc_Print(1, ":");
  for (int id : leaves) Abc_Print(1, " %d", id);
  Abc_Print(1, ":");
  const bool exactRoots = (roots == result.roots);
  for (unsigned baseMask : result.masks) {
    unsigned mask = baseMask;
    if (!exactRoots) {
      mask = 0;
      for (unsigned c = 0; c < (1u << roots.len); ++c) {
        unsigned base = 0;
        for (uint8_t i = 0; i < roots.len; ++i)
          if (Lsv_CutContains(result.roots, roots[i]))
            base = (base << 1) | ((c >> (roots.len - 1 - i)) & 1u);
        if ((baseMask >> base) & 1u) mask |= 1u << c;
      }
    }
    Abc_Print(1, " %X", mask);
  }
  Abc_Print(1, "\n");
}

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
  const auto winners = Search(ntk, k, l).run();
  if (winners.empty()) return 0;

  NetworkContext ctx(ntk);
  std::vector<const Winners::value_type*> ordered;
  ordered.reserve(winners.size());
  for (const auto& item : winners) ordered.push_back(&item);
  std::stable_sort(ordered.begin(), ordered.end(), [](const auto* a, const auto* b) {
    return a->first.size() < b->first.size();
  });

  std::map<std::pair<Cut, Region>, std::vector<FlexResult>> cache;
  for (const auto* item : ordered) {
    std::unique_ptr<Miter> miter;
    for (const auto& leaves : item->second) {
      auto& results = cache[{leaves, cutRegion(ntk, item->first, leaves)}];
      auto found = std::find_if(results.begin(), results.end(), [&](const FlexResult& result) {
        return Lsv_CutSubsumes(result.roots, item->first);
      });
      if (found == results.end()) {
        if (!miter) {
          miter = std::make_unique<Miter>(ctx, item->first, item->second);
          miter->setContextBoundaries(&item->second);
        }
        results.push_back({item->first, miter->compute(leaves)});
        found = results.end() - 1;
      }
      printFlex(item->first, leaves, *found);
    }
  }
  return 0;
}
