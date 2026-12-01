#include "lsvCut.h"

#include "aig/aig/aig.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

using Cut = std::vector<int>;

struct KlCut {
  Cut roots;
  Cut leaves;
  Cut region;
  int size;
};

int MsbBit(unsigned pattern, int index, int width) {
  return static_cast<int>((pattern >> (width - 1 - index)) & 1u);
}

uint32_t AllMask(int nRoots) {
  return (1u << (1u << nRoots)) - 1u;
}

enum TagBit {
  kTagRoot = 1,
  kTagLeaf = 2,
  kTagSeen = 4,
  kTagReached = 8,
  kTagInterior = 16,
  kTagWalk = 32
};

// Reused across cut checks so a large network does not reallocate per candidate.
struct Scratch {
  std::vector<unsigned char> tag;
  std::vector<int> touched;
  std::vector<int> stack;
  std::vector<int> interior;

  void Ensure(int nObjs) {
    if (static_cast<int>(tag.size()) < nObjs) tag.assign(nObjs, 0);
  }
  void Set(int id, unsigned bit) {
    unsigned char prev = tag[id];
    if (prev == 0) touched.push_back(id);
    tag[id] = static_cast<unsigned char>(prev | bit);
  }
  void Clear() {
    for (int id : touched) tag[id] = 0;
    touched.clear();
    stack.clear();
    interior.clear();
  }
  void ClearBit(unsigned bit) {
    unsigned char mask = static_cast<unsigned char>(~bit);
    for (int id : touched) tag[id] &= mask;
  }
};

struct ScratchGuard {
  Scratch* scratch;
  explicit ScratchGuard(Scratch* value) : scratch(value) {}
  ~ScratchGuard() { scratch->Clear(); }
};

bool CollectInterior(Abc_Ntk_t* pNtk, const Cut& roots, Scratch& scratch) {
  scratch.stack.clear();
  for (int root : roots) {
    scratch.Set(root, kTagSeen);
    scratch.stack.push_back(root);
  }
  while (!scratch.stack.empty()) {
    int id = scratch.stack.back();
    scratch.stack.pop_back();
    if (scratch.tag[id] & kTagLeaf) {
      scratch.Set(id, kTagReached);
      continue;
    }
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsCi(pObj)) return false;
    if (Abc_AigNodeIsConst(pObj)) continue;
    if (!Abc_AigNodeIsAnd(pObj)) return false;
    if ((scratch.tag[id] & kTagRoot) == 0) {
      scratch.Set(id, kTagInterior);
      scratch.interior.push_back(id);
    }
    for (int k = 0; k < 2; ++k) {
      int fanin = Abc_ObjId(Abc_ObjFanin(pObj, k));
      if (scratch.tag[fanin] & kTagSeen) continue;
      scratch.Set(fanin, kTagSeen);
      scratch.stack.push_back(fanin);
    }
  }
  return true;
}

// True when some path from u down to a PI avoids every other leaf.
bool ReachesPi(Abc_Ntk_t* pNtk, int u, Scratch& scratch) {
  Abc_Obj_t* pObj = Abc_NtkObj(pNtk, u);
  if (Abc_ObjIsCi(pObj)) return true;
  if (!Abc_AigNodeIsAnd(pObj)) return false;
  scratch.stack.clear();
  for (int k = 0; k < 2; ++k) {
    int fanin = Abc_ObjId(Abc_ObjFanin(pObj, k));
    if (scratch.tag[fanin] & kTagLeaf) continue;
    if (scratch.tag[fanin] & kTagWalk) continue;
    scratch.Set(fanin, kTagWalk);
    scratch.stack.push_back(fanin);
  }
  bool found = false;
  while (!scratch.stack.empty()) {
    int id = scratch.stack.back();
    scratch.stack.pop_back();
    Abc_Obj_t* pCur = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsCi(pCur)) {
      found = true;
      break;
    }
    if (Abc_AigNodeIsConst(pCur) || !Abc_AigNodeIsAnd(pCur)) continue;
    for (int k = 0; k < 2; ++k) {
      int fanin = Abc_ObjId(Abc_ObjFanin(pCur, k));
      if ((scratch.tag[fanin] & (kTagLeaf | kTagWalk)) != 0) continue;
      scratch.Set(fanin, kTagWalk);
      scratch.stack.push_back(fanin);
    }
  }
  scratch.ClearBit(kTagWalk);
  scratch.stack.clear();
  return found;
}

bool ValidateKlCut(Abc_Ntk_t* pNtk, const Cut& roots, const Cut& leaves, int k, int l,
                   Scratch& scratch, int* pSize) {
  if (roots.empty() || static_cast<int>(roots.size()) > l) return false;
  if (static_cast<int>(leaves.size()) > k) return false;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  scratch.Ensure(nObjs);
  ScratchGuard guard(&scratch);
  for (int root : roots) {
    if (root < 0 || root >= nObjs) return false;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, root);
    if (!pObj || !Abc_AigNodeIsAnd(pObj)) return false;
    scratch.Set(root, kTagRoot);
  }
  for (int leaf : leaves) {
    if (leaf < 0 || leaf >= nObjs || (scratch.tag[leaf] & kTagRoot)) return false;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, leaf);
    if (!pObj || !(Abc_ObjIsCi(pObj) || Abc_AigNodeIsAnd(pObj))) return false;
    scratch.Set(leaf, kTagLeaf);
  }
  if (!CollectInterior(pNtk, roots, scratch)) return false;
  for (int leaf : leaves) {
    if ((scratch.tag[leaf] & kTagReached) == 0) return false;
    if (!ReachesPi(pNtk, leaf, scratch)) return false;
  }
  for (int id : scratch.interior) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    Abc_Obj_t* pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      int fanout = Abc_ObjId(pFanout);
      unsigned tags = scratch.tag[fanout];
      if ((tags & (kTagInterior | kTagRoot)) == 0) return false;
    }
  }
  *pSize = static_cast<int>(roots.size() + scratch.interior.size());
  return true;
}

// Nodes strictly between the roots and the leaves. Empty if the pair is not a cut.
Cut CutInterior(Abc_Ntk_t* pNtk, const Cut& roots, const Cut& leaves, Scratch& scratch) {
  scratch.Ensure(Abc_NtkObjNumMax(pNtk));
  ScratchGuard guard(&scratch);
  for (int root : roots) scratch.Set(root, kTagRoot);
  for (int leaf : leaves) scratch.Set(leaf, kTagLeaf);
  if (!CollectInterior(pNtk, roots, scratch)) return Cut();
  Cut interior = scratch.interior;
  std::sort(interior.begin(), interior.end());
  return interior;
}

// One PA1 cut of one root, plus the AND nodes from that root down to the cut.
// Base cuts are built from these. A cut that adds an interior node as a root has
// the same leaves and the same size, so it is printed from the base afterwards.
struct KlPair {
  int root;
  Cut leaves;
  Cut region;
};

struct KlSearch {
  Abc_Ntk_t* pNtk;
  int k;
  int l;
  std::vector<KlPair> pairs;
  std::vector<std::vector<int>> byLeaf;
  std::vector<std::vector<int>> bySize;
  std::vector<int> inS;
  std::vector<int> inU;
  std::vector<int> mark;
  std::vector<char> isRoot;
  std::vector<int> chosen;
  Cut leaves;
  int stamp;
  int sizeS;
  int best;
  std::vector<KlCut> results;
  std::set<std::pair<Cut, Cut>> seen;
  std::map<Cut, bool> escapes;

  KlSearch() : pNtk(nullptr), k(0), l(0), stamp(0), sizeS(0), best(0) {}

  bool Fits(const KlPair& pair) const {
    if (isRoot[pair.root] || inU[pair.root]) return false;
    size_t extra = 0;
    for (int leaf : pair.leaves) {
      if (isRoot[leaf] || inS[leaf]) return false;
      if (!inU[leaf]) ++extra;
    }
    if (leaves.size() + extra > static_cast<size_t>(k)) return false;
    for (int node : pair.region) {
      if (inU[node]) return false;
    }
    return true;
  }

  void Push(int index) {
    const KlPair& pair = pairs[index];
    for (int node : pair.region) {
      if (inS[node]++ == 0) ++sizeS;
    }
    for (int leaf : pair.leaves) {
      if (inU[leaf]++ == 0) leaves.push_back(leaf);
    }
    isRoot[pair.root] = 1;
    chosen.push_back(index);
  }

  void Pop() {
    const KlPair& pair = pairs[chosen.back()];
    chosen.pop_back();
    isRoot[pair.root] = 0;
    for (int leaf : pair.leaves) {
      if (--inU[leaf] == 0) {
        leaves.erase(std::find(leaves.begin(), leaves.end(), leaf));
      }
    }
    for (int node : pair.region) {
      if (--inS[node] == 0) --sizeS;
    }
  }

  // Some fanout is outside S. A primary output counts: it is never in S.
  bool LeavesS(int id) const {
    Abc_Obj_t* fanout;
    int j;
    Abc_ObjForEachFanout(Abc_NtkObj(pNtk, id), fanout, j) {
      if (!inS[Abc_ObjId(fanout)]) return true;
    }
    return false;
  }

  // Some path from this leaf reaches a PI without passing through another leaf.
  bool Escapes(int leaf) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, leaf);
    if (Abc_ObjIsCi(pObj)) return true;
    if (!Abc_AigNodeIsAnd(pObj)) return false;
    ++stamp;
    std::vector<Abc_Obj_t*> stack{Abc_ObjFanin0(pObj), Abc_ObjFanin1(pObj)};
    while (!stack.empty()) {
      Abc_Obj_t* t = stack.back();
      stack.pop_back();
      if (!t) continue;
      int id = Abc_ObjId(t);
      if (inU[id] || mark[id] == stamp || Abc_AigNodeIsConst(t)) continue;
      if (Abc_ObjIsCi(t)) return true;
      if (!Abc_AigNodeIsAnd(t)) continue;
      mark[id] = stamp;
      stack.push_back(Abc_ObjFanin0(t));
      stack.push_back(Abc_ObjFanin1(t));
    }
    return false;
  }

  void Record() {
    for (int index : chosen) {
      for (int node : pairs[index].region) {
        if (!isRoot[node] && LeavesS(node)) return;
      }
    }
    if (sizeS < best) return;
    if (sizeS > best) {
      best = sizeS;
      results.clear();
      seen.clear();
    }
    KlCut cut;
    for (int index : chosen) {
      cut.roots.push_back(pairs[index].root);
      cut.region.insert(cut.region.end(), pairs[index].region.begin(), pairs[index].region.end());
    }
    cut.leaves = leaves;
    std::sort(cut.roots.begin(), cut.roots.end());
    std::sort(cut.leaves.begin(), cut.leaves.end());
    std::sort(cut.region.begin(), cut.region.end());
    cut.region.erase(std::unique(cut.region.begin(), cut.region.end()), cut.region.end());
    if (!seen.insert({cut.roots, cut.leaves}).second) return;
    cut.size = sizeS;
    results.push_back(std::move(cut));
  }

  void Try(int index, int depth) {
    if (!Fits(pairs[index])) return;
    Push(index);
    bool ok = true;
    for (int chosenIndex : chosen) ok = ok && LeavesS(pairs[chosenIndex].root);
    if (ok) {
      Cut key = leaves;
      std::sort(key.begin(), key.end());
      auto it = escapes.find(key);
      if (it == escapes.end()) {
        for (size_t i = 0; ok && i < leaves.size(); ++i) ok = Escapes(leaves[i]);
        escapes.emplace(std::move(key), ok);
      } else {
        ok = it->second;
      }
    }
    // A root that no longer leaves S, or a leaf with no private path to a PI,
    // stays that way when another root is added.
    if (ok) {
      Record();
      if (depth + 1 < l) Search(index + 1, depth + 1);
    }
    Pop();
  }

  // Pairs are ordered by decreasing region size, so this stays true for later pairs.
  bool Hopeless(int index, int depth) const {
    int room = l - depth;
    if (room < 0) room = 0;
    return sizeS + room * static_cast<int>(pairs[index].region.size()) < best;
  }

  void Search(int start, int depth) {
    if (depth == 0) {
      for (int j = 0; j < static_cast<int>(pairs.size()) && !Hopeless(j, 0); ++j) Try(j, 0);
      return;
    }
    int end = start;
    for (int len = static_cast<int>(pairs.size()) - end; len > 0;) {
      int half = len / 2;
      if (!Hopeless(end + half, depth)) {
        end += half + 1;
        len -= half + 1;
      } else {
        len = half;
      }
    }
    std::vector<std::pair<const int*, const int*>> runs;
    for (int leaf : leaves) {
      const std::vector<int>& hits = byLeaf[leaf];
      const int* begin = std::lower_bound(hits.data(), hits.data() + hits.size(), start);
      const int* stop = std::lower_bound(begin, hits.data() + hits.size(), end);
      if (begin < stop) runs.push_back({begin, stop});
    }
    while (true) {
      int next = end;
      for (const auto& run : runs) {
        if (run.first < run.second && *run.first < next) next = *run.first;
      }
      if (next == end) break;
      for (auto& run : runs) {
        if (run.first < run.second && *run.first == next) ++run.first;
      }
      Try(next, depth);
    }
    for (size_t size = 1; size + leaves.size() <= static_cast<size_t>(k); ++size) {
      const std::vector<int>& hits = bySize[size];
      for (auto it = std::lower_bound(hits.begin(), hits.end(), start); it != hits.end(); ++it) {
        if (Hopeless(*it, depth)) break;
        bool disjoint = true;
        for (int leaf : pairs[*it].leaves) disjoint = disjoint && !inU[leaf];
        if (disjoint) Try(*it, depth);
      }
    }
  }
};

std::vector<KlCut> SearchBaseCuts(Abc_Ntk_t* pNtk, int k, int l,
                                  const std::vector<std::vector<Cut>>& cuts) {
  KlSearch search;
  search.pNtk = pNtk;
  search.k = k;
  search.l = l;
  int nObjs = Abc_NtkObjNumMax(pNtk);
  search.inS.assign(nObjs, 0);
  search.inU.assign(nObjs, 0);
  search.mark.assign(nObjs, 0);
  search.isRoot.assign(nObjs, 0);
  std::vector<char> inCut(nObjs, 0);
  for (int node = 0; node < static_cast<int>(cuts.size()); ++node) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, node);
    if (!pObj || !Abc_AigNodeIsAnd(pObj)) continue;
    for (const Cut& cut : cuts[node]) {
      if (cut.empty() || std::binary_search(cut.begin(), cut.end(), node)) continue;
      KlPair pair;
      pair.root = node;
      pair.leaves = cut;
      for (int leaf : cut) {
        if (leaf >= 0 && leaf < nObjs) inCut[leaf] = 1;
      }
      std::vector<Abc_Obj_t*> stack{pObj};
      ++search.stamp;
      bool separated = true;
      while (!stack.empty()) {
        Abc_Obj_t* t = stack.back();
        stack.pop_back();
        if (!t) continue;
        int id = Abc_ObjId(t);
        if (id < 0 || id >= nObjs) continue;
        if (inCut[id] || search.mark[id] == search.stamp || Abc_AigNodeIsConst(t)) continue;
        if (!Abc_AigNodeIsAnd(t)) {
          separated = false;
          break;
        }
        search.mark[id] = search.stamp;
        pair.region.push_back(id);
        stack.push_back(Abc_ObjFanin0(t));
        stack.push_back(Abc_ObjFanin1(t));
      }
      for (int leaf : cut) {
        if (leaf >= 0 && leaf < nObjs) inCut[leaf] = 0;
      }
      if (separated && !pair.region.empty()) search.pairs.push_back(std::move(pair));
    }
  }
  std::stable_sort(search.pairs.begin(), search.pairs.end(),
                   [](const KlPair& a, const KlPair& b) { return a.region.size() > b.region.size(); });
  search.byLeaf.resize(nObjs);
  search.bySize.resize(k + 1);
  for (int j = 0; j < static_cast<int>(search.pairs.size()); ++j) {
    for (int leaf : search.pairs[j].leaves) {
      if (leaf >= 0 && leaf < nObjs) search.byLeaf[leaf].push_back(j);
    }
    size_t nLeaves = search.pairs[j].leaves.size();
    if (nLeaves < search.bySize.size()) search.bySize[nLeaves].push_back(j);
  }
  search.Search(0, 0);
  return std::move(search.results);
}

void MarkCone(Abc_Ntk_t* pNtk, int start, const std::vector<char>* stop,
              std::vector<char>& mark) {
  std::vector<int> stack(1, start);
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (id < 0 || id >= static_cast<int>(mark.size()) || mark[id]) continue;
    mark[id] = 1;
    if (stop && (*stop)[id]) continue;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (!pObj || !Abc_AigNodeIsAnd(pObj)) continue;
    stack.push_back(Abc_ObjId(Abc_ObjFanin0(pObj)));
    stack.push_back(Abc_ObjId(Abc_ObjFanin1(pObj)));
  }
}

std::vector<Abc_Obj_t*> TopoAnds(Abc_Ntk_t* pNtk) {
  std::vector<int> indeg(Abc_NtkObjNumMax(pNtk), -1);
  std::vector<std::vector<int>> succ(indeg.size());
  Abc_Obj_t* pObj;
  int i;
  Abc_AigForEachAnd(pNtk, pObj, i) { indeg[Abc_ObjId(pObj)] = 0; }
  Abc_AigForEachAnd(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    for (int k = 0; k < 2; ++k) {
      Abc_Obj_t* pFanin = Abc_ObjFanin(pObj, k);
      if (!Abc_AigNodeIsAnd(pFanin)) continue;
      succ[Abc_ObjId(pFanin)].push_back(id);
      indeg[id]++;
    }
  }
  std::vector<int> ready;
  for (int id = 0; id < static_cast<int>(indeg.size()); ++id) {
    if (indeg[id] == 0) ready.push_back(id);
  }
  std::sort(ready.begin(), ready.end());
  std::vector<Abc_Obj_t*> order;
  std::vector<char> inQueue(indeg.size(), 0);
  for (int id : ready) inQueue[id] = 1;
  size_t head = 0;
  while (head < ready.size()) {
    int id = ready[head++];
    order.push_back(Abc_NtkObj(pNtk, id));
    std::vector<int> next = succ[id];
    std::sort(next.begin(), next.end());
    for (int fanout : next) {
      if (--indeg[fanout] == 0 && !inQueue[fanout]) {
        inQueue[fanout] = 1;
        ready.push_back(fanout);
      }
    }
  }
  return order;
}

Abc_Obj_t* MappedChild(const std::vector<Abc_Obj_t*>& image, Abc_Obj_t* pFanin, int complBit) {
  int id = Abc_ObjId(pFanin);
  if (id < 0 || id >= static_cast<int>(image.size()) || image[id] == nullptr) return nullptr;
  return Abc_ObjNotCond(image[id], complBit);
}

struct SatGuard {
  Abc_Ntk_t* ntk;
  Aig_Man_t* aig;
  Cnf_Dat_t* cnf;
  sat_solver* sat;
  SatGuard() : ntk(nullptr), aig(nullptr), cnf(nullptr), sat(nullptr) {}
  SatGuard(const SatGuard&) = delete;
  SatGuard& operator=(const SatGuard&) = delete;
  SatGuard(SatGuard&& other) noexcept
      : ntk(other.ntk), aig(other.aig), cnf(other.cnf), sat(other.sat) {
    other.ntk = nullptr;
    other.aig = nullptr;
    other.cnf = nullptr;
    other.sat = nullptr;
  }
  SatGuard& operator=(SatGuard&& other) noexcept {
    if (this != &other) {
      if (sat) sat_solver_delete(sat);
      if (cnf) Cnf_DataFree(cnf);
      if (aig) Aig_ManStop(aig);
      if (ntk) Abc_NtkDelete(ntk);
      ntk = other.ntk;
      aig = other.aig;
      cnf = other.cnf;
      sat = other.sat;
      other.ntk = nullptr;
      other.aig = nullptr;
      other.cnf = nullptr;
      other.sat = nullptr;
    }
    return *this;
  }
  ~SatGuard() {
    if (sat) sat_solver_delete(sat);
    if (cnf) Cnf_DataFree(cnf);
    if (aig) Aig_ManStop(aig);
    if (ntk) Abc_NtkDelete(ntk);
  }
};


unsigned NaturalPattern(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order, const Cut& roots,
                        const Cut& leaves, unsigned pattern) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int n = static_cast<int>(leaves.size());
  std::vector<char> inCone(nObjs, 0);
  std::vector<char> isLeaf(nObjs, 0);
  for (int leaf : leaves) isLeaf[leaf] = 1;
  std::vector<int> stack = roots;
  for (int root : roots) inCone[root] = 1;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (isLeaf[id]) continue;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (!pObj || !Abc_AigNodeIsAnd(pObj)) continue;
    for (int k = 0; k < 2; ++k) {
      int fanin = Abc_ObjId(Abc_ObjFanin(pObj, k));
      if (inCone[fanin]) continue;
      inCone[fanin] = 1;
      stack.push_back(fanin);
    }
  }
  std::vector<unsigned char> val(nObjs, 0);
  val[Abc_ObjId(Abc_AigConst1(pNtk))] = 1;
  for (int b = 0; b < n; ++b) val[leaves[b]] = static_cast<unsigned char>(MsbBit(pattern, b, n));
  for (Abc_Obj_t* pAnd : order) {
    int id = Abc_ObjId(pAnd);
    if (!inCone[id] || isLeaf[id]) continue;
    unsigned char left = val[Abc_ObjId(Abc_ObjFanin0(pAnd))] ^ static_cast<unsigned char>(Abc_ObjFaninC0(pAnd));
    unsigned char right = val[Abc_ObjId(Abc_ObjFanin1(pAnd))] ^ static_cast<unsigned char>(Abc_ObjFaninC1(pAnd));
    val[id] = static_cast<unsigned char>(left & right);
  }
  unsigned packed = 0;
  for (int root : roots) packed = (packed << 1) | val[root];
  return packed;
}

int LeafPatternStatus(Abc_Ntk_t* pNtk, const Cut& leaves, unsigned pattern) {
  int n = static_cast<int>(leaves.size());
  std::vector<int> pinned(Abc_NtkObjNumMax(pNtk), -1);
  for (int b = 0; b < n; ++b) {
    int bit = MsbBit(pattern, b, n);
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, leaves[b]);
    if (Abc_AigNodeIsConst(pObj)) {
      if (bit != 1) return 0;
      continue;
    }
    if (!Abc_ObjIsCi(pObj)) return -1;
    if (pinned[leaves[b]] == (1 - bit)) return 0;
    pinned[leaves[b]] = bit;
  }
  return 1;
}

bool GateBit(Abc_Ntk_t* pNtk, int root, const Cut& leaves, unsigned pattern, unsigned* bit) {
  Abc_Obj_t* pObj = Abc_NtkObj(pNtk, root);
  if (!pObj || !Abc_AigNodeIsAnd(pObj)) return false;
  int n = static_cast<int>(leaves.size());
  int fan[2] = {static_cast<int>(Abc_ObjId(Abc_ObjFanin0(pObj))),
                static_cast<int>(Abc_ObjId(Abc_ObjFanin1(pObj)))};
  int complBit[2] = {Abc_ObjFaninC0(pObj), Abc_ObjFaninC1(pObj)};
  unsigned bits[2];
  for (int t = 0; t < 2; ++t) {
    Abc_Obj_t* pFan = Abc_NtkObj(pNtk, fan[t]);
    if (Abc_AigNodeIsConst(pFan)) {
      bits[t] = static_cast<unsigned>(1 ^ complBit[t]);
      continue;
    }
    int index = -1;
    for (int b = 0; b < n; ++b) {
      if (leaves[b] == fan[t]) index = b;
    }
    if (index < 0) return false;
    bits[t] = static_cast<unsigned>(MsbBit(pattern, index, n) ^ complBit[t]);
  }
  *bit = bits[0] & bits[1];
  return true;
}

// Conflicts spent on the shared miter before rebuilding that pattern with constant roots.
// Easy counterexamples finish below this. The constant-root miter then runs with no conflict cap.
static const int kForceConflictLimit = 1000;
// EvalForce may prove a bit allowed. A longer run would repeat the hard unsatisfiable
// question that the equality sweep answers locally, so this budget only keeps the easy cases.
static const int kEvalConflicts = 64;
static const int kSimWords = 32;

// 2048 random inputs, 64 per word. Used only to prove that a leaf pattern occurs or that a
// forcing changes a primary output. A bit simulation does not refute is still decided by SAT.
struct WordSim {
  int nObjs;
  int nPo;
  int walk;
  int sideGen;
  std::vector<uint64_t> val;
  std::vector<uint64_t> side;
  std::vector<uint64_t> po;
  std::vector<int> poDriver;
  std::vector<int> poCompl;
  std::vector<std::vector<int>> andFanout;
  std::vector<int> mark;
  std::vector<int> stamp;
  std::vector<int> fan0;
  std::vector<int> fan1;
  std::vector<unsigned char> comp0;
  std::vector<unsigned char> comp1;

  WordSim() : nObjs(0), nPo(0), walk(1), sideGen(1) {}

  void Build(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order) {
    nObjs = Abc_NtkObjNumMax(pNtk);
    nPo = Abc_NtkPoNum(pNtk);
    poDriver.resize(nPo);
    poCompl.resize(nPo);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachPo(pNtk, pObj, i) {
      poDriver[i] = Abc_ObjId(Abc_ObjFanin0(pObj));
      poCompl[i] = Abc_ObjFaninC0(pObj);
    }
    andFanout.assign(nObjs, std::vector<int>());
    fan0.assign(nObjs, -1);
    fan1.assign(nObjs, -1);
    comp0.assign(nObjs, 0);
    comp1.assign(nObjs, 0);
    Abc_AigForEachAnd(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      fan0[id] = Abc_ObjId(Abc_ObjFanin0(pObj));
      fan1[id] = Abc_ObjId(Abc_ObjFanin1(pObj));
      comp0[id] = static_cast<unsigned char>(Abc_ObjFaninC0(pObj));
      comp1[id] = static_cast<unsigned char>(Abc_ObjFaninC1(pObj));
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) {
        if (Abc_AigNodeIsAnd(pFanout)) andFanout[id].push_back(Abc_ObjId(pFanout));
      }
    }
    mark.assign(nObjs, 0);
    stamp.assign(nObjs, 0);
    val.assign(static_cast<size_t>(nObjs) * kSimWords, 0);
    side.assign(val.size(), 0);
    po.assign(static_cast<size_t>(nPo) * kSimWords, 0);
    uint64_t rng = 0x12345678ull;
    auto next = [&rng]() {
      rng ^= rng << 13;
      rng ^= rng >> 7;
      rng ^= rng << 17;
      return rng;
    };
    int constId = Abc_ObjId(Abc_AigConst1(pNtk));
    for (int w = 0; w < kSimWords; ++w) val[static_cast<size_t>(constId) * kSimWords + w] = ~0ull;
    Abc_NtkForEachCi(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      for (int w = 0; w < kSimWords; ++w) {
        val[static_cast<size_t>(id) * kSimWords + w] = next();
      }
    }
    for (Abc_Obj_t* pAnd : order) {
      int id = Abc_ObjId(pAnd);
      for (int w = 0; w < kSimWords; ++w) {
        uint64_t left = val[static_cast<size_t>(fan0[id]) * kSimWords + w];
        uint64_t right = val[static_cast<size_t>(fan1[id]) * kSimWords + w];
        if (comp0[id]) left = ~left;
        if (comp1[id]) right = ~right;
        val[static_cast<size_t>(id) * kSimWords + w] = left & right;
      }
    }
    for (int p = 0; p < nPo; ++p) {
      for (int w = 0; w < kSimWords; ++w) {
        uint64_t bit = val[static_cast<size_t>(poDriver[p]) * kSimWords + w];
        if (poCompl[p]) bit = ~bit;
        po[static_cast<size_t>(p) * kSimWords + w] = bit;
      }
    }
  }

  uint64_t Read(int id, int word) const {
    size_t index = static_cast<size_t>(id) * kSimWords + word;
    if (stamp[id] == sideGen) return side[index];
    return val[index];
  }

  // True when some primary output's driver is in the fanout cone of the roots.
  bool AffectsPo(const Cut& roots) {
    if (++walk == 0) {
      std::fill(mark.begin(), mark.end(), 0);
      walk = 1;
    }
    std::vector<int> queue = roots;
    for (int root : roots) {
      if (root >= 0 && root < nObjs) mark[root] = walk;
    }
    for (size_t q = 0; q < queue.size(); ++q) {
      int id = queue[q];
      if (id < 0 || id >= nObjs) continue;
      for (int fanout : andFanout[id]) {
        if (mark[fanout] == walk) continue;
        mark[fanout] = walk;
        queue.push_back(fanout);
      }
    }
    for (int p = 0; p < nPo; ++p) {
      int drv = poDriver[p];
      if (drv >= 0 && drv < nObjs && mark[drv] == walk) return true;
    }
    return false;
  }

  void Refute(const std::vector<Abc_Obj_t*>& order, const Cut& roots, const Cut& leaves,
              const std::vector<unsigned>& natural, std::vector<char>& seen,
              std::vector<uint32_t>& forbidden) {
    if (++walk == 0) {
      std::fill(mark.begin(), mark.end(), 0);
      walk = 1;
    }
    int n = static_cast<int>(leaves.size());
    int m = static_cast<int>(roots.size());
    std::vector<int> queue = roots;
    for (int root : roots) mark[root] = walk;
    for (size_t q = 0; q < queue.size(); ++q) {
      for (int fanout : andFanout[queue[q]]) {
        if (mark[fanout] == walk) continue;
        mark[fanout] = walk;
        queue.push_back(fanout);
      }
    }
    std::vector<int> recompute;
    for (Abc_Obj_t* pAnd : order) {
      int id = Abc_ObjId(pAnd);
      if (mark[id] != walk) continue;
      bool isRoot = false;
      for (int root : roots) {
        if (root == id) {
          isRoot = true;
          break;
        }
      }
      if (!isRoot) recompute.push_back(id);
    }
    std::vector<int> watch;
    for (int p = 0; p < nPo; ++p) {
      if (mark[poDriver[p]] == walk) watch.push_back(p);
    }
    auto patternAt = [&](int word, int bit) {
      unsigned u = 0;
      for (int b = 0; b < n; ++b) {
        uint64_t value = val[static_cast<size_t>(leaves[b]) * kSimWords + word];
        u = (u << 1) | static_cast<unsigned>((value >> bit) & 1ull);
      }
      return u;
    };
    for (int w = 0; w < kSimWords; ++w) {
      for (int bit = 0; bit < 64; ++bit) seen[patternAt(w, bit)] = 1;
    }
    if (watch.empty()) return;
    unsigned nRoot = 1u << m;
    for (unsigned c = 0; c < nRoot; ++c) {
      if (++sideGen == 0) {
        std::fill(stamp.begin(), stamp.end(), 0);
        sideGen = 1;
      }
      for (int j = 0; j < m; ++j) {
        uint64_t forced = MsbBit(c, j, m) ? ~0ull : 0ull;
        int id = roots[j];
        for (int w = 0; w < kSimWords; ++w) {
          side[static_cast<size_t>(id) * kSimWords + w] = forced;
        }
        stamp[id] = sideGen;
      }
      for (int id : recompute) {
        for (int w = 0; w < kSimWords; ++w) {
          uint64_t left = Read(fan0[id], w);
          uint64_t right = Read(fan1[id], w);
          if (comp0[id]) left = ~left;
          if (comp1[id]) right = ~right;
          side[static_cast<size_t>(id) * kSimWords + w] = left & right;
        }
        stamp[id] = sideGen;
      }
      for (int w = 0; w < kSimWords; ++w) {
        uint64_t diff = 0;
        for (int p : watch) {
          uint64_t now = Read(poDriver[p], w);
          if (poCompl[p]) now = ~now;
          diff |= now ^ po[static_cast<size_t>(p) * kSimWords + w];
        }
        if (diff == 0) continue;
        for (int bit = 0; bit < 64; ++bit) {
          if (((diff >> bit) & 1ull) == 0) continue;
          unsigned u = patternAt(w, bit);
          if (c == natural[u]) continue;
          forbidden[u] |= 1u << c;
        }
      }
    }
  }
};

// Miter for one cut. pattern < 0 gives each root its own primary input. pattern >= 0 ties the
// roots to those constants so structural hashing can fold the forced copy.
struct FlexMiter {
  SatGuard guard;
  int nLeaves;
  int nRoots;
  bool constRoots;
  bool trivialUnsat;
  std::vector<int> leafVars;
  std::vector<int> rootVars;
  int diffVar;

  FlexMiter()
      : nLeaves(0), nRoots(0), constRoots(false), trivialUnsat(false), diffVar(-1) {}

  bool Build(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order, const Cut& roots,
             const Cut& leaves, int pattern, bool compact) {
    nLeaves = static_cast<int>(leaves.size());
    nRoots = static_cast<int>(roots.size());
    constRoots = pattern >= 0;
    int nObjs = Abc_NtkObjNumMax(pNtk);
    std::vector<char> isRoot(nObjs, 0);
    for (int root : roots) isRoot[root] = 1;
    std::vector<char> inTfo(nObjs, 0);
    std::vector<int> tfoQueue = roots;
    for (int root : roots) inTfo[root] = 1;
    for (size_t q = 0; q < tfoQueue.size(); ++q) {
      Abc_Obj_t* pCur = Abc_NtkObj(pNtk, tfoQueue[q]);
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pCur, pFanout, j) {
        if (!Abc_AigNodeIsAnd(pFanout)) continue;
        int id = Abc_ObjId(pFanout);
        if (inTfo[id]) continue;
        inTfo[id] = 1;
        tfoQueue.push_back(id);
      }
    }
    std::vector<Abc_Obj_t*> affected;
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachPo(pNtk, pObj, i) {
      int drv = Abc_ObjId(Abc_ObjFanin0(pObj));
      if (drv >= 0 && drv < nObjs && inTfo[drv]) affected.push_back(pObj);
    }
    if (affected.empty()) {
      trivialUnsat = true;
      return true;
    }

    std::vector<char> needC(nObjs, 0);
    std::vector<char> needC2(nObjs, 0);
    for (Abc_Obj_t* pPo : affected) {
      MarkCone(pNtk, Abc_ObjId(Abc_ObjFanin0(pPo)), nullptr, needC);
      MarkCone(pNtk, Abc_ObjId(Abc_ObjFanin0(pPo)), &isRoot, needC2);
    }
    for (int leaf : leaves) MarkCone(pNtk, leaf, nullptr, needC);

    guard.ntk = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    Abc_Aig_t* pMan = static_cast<Abc_Aig_t*>(guard.ntk->pManFunc);
    std::vector<Abc_Obj_t*> mapC(nObjs, nullptr);
    std::vector<Abc_Obj_t*> mapC2(nObjs, nullptr);
    int constId = Abc_ObjId(Abc_AigConst1(pNtk));
    mapC[constId] = Abc_AigConst1(guard.ntk);
    mapC2[constId] = Abc_AigConst1(guard.ntk);

    int nCi = 0;
    Abc_NtkForEachCi(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      if (!needC[id] && !needC2[id]) continue;
      Abc_Obj_t* pPi = Abc_NtkCreatePi(guard.ntk);
      mapC[id] = pPi;
      mapC2[id] = pPi;
      ++nCi;
    }
    for (int j = 0; j < nRoots; ++j) {
      if (pattern < 0) {
        mapC2[roots[j]] = Abc_NtkCreatePi(guard.ntk);
      } else {
        int bit = MsbBit(static_cast<unsigned>(pattern), j, nRoots);
        mapC2[roots[j]] = Abc_ObjNotCond(Abc_AigConst1(guard.ntk), bit ? 0 : 1);
      }
    }

    for (Abc_Obj_t* pAnd : order) {
      int id = Abc_ObjId(pAnd);
      if (!needC[id] && !needC2[id]) continue;
      if (needC[id]) {
        Abc_Obj_t* p0 = MappedChild(mapC, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
        Abc_Obj_t* p1 = MappedChild(mapC, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
        if (!p0 || !p1) return false;
        mapC[id] = Abc_AigAnd(pMan, p0, p1);
      }
      if (isRoot[id]) continue;
      if (!needC2[id]) continue;
      if (!inTfo[id]) {
        if (!mapC[id]) return false;
        mapC2[id] = mapC[id];
      } else {
        Abc_Obj_t* p0 = MappedChild(mapC2, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
        Abc_Obj_t* p1 = MappedChild(mapC2, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
        if (!p0 || !p1) return false;
        mapC2[id] = Abc_AigAnd(pMan, p0, p1);
      }
    }

    std::vector<Abc_Obj_t*> xors;
    for (Abc_Obj_t* pPo : affected) {
      int drv = Abc_ObjId(Abc_ObjFanin0(pPo));
      if (!mapC[drv] || !mapC2[drv]) return false;
      Abc_Obj_t* pC = Abc_ObjNotCond(mapC[drv], Abc_ObjFaninC0(pPo));
      Abc_Obj_t* pC2 = Abc_ObjNotCond(mapC2[drv], Abc_ObjFaninC0(pPo));
      xors.push_back(Abc_AigXor(pMan, pC, pC2));
    }
    Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(guard.ntk));
    if (!xors.empty()) {
      pMu = xors[0];
      for (size_t t = 1; t < xors.size(); ++t) pMu = Abc_AigOr(pMan, pMu, xors[t]);
    }
    for (int leaf : leaves) {
      if (!mapC[leaf]) return false;
      Abc_ObjAddFanin(Abc_NtkCreatePo(guard.ntk), mapC[leaf]);
    }
    Abc_ObjAddFanin(Abc_NtkCreatePo(guard.ntk), pMu);

    guard.aig = Abc_NtkToDar(guard.ntk, 0, 0);
    if (!guard.aig) return false;
    int expectCi = nCi + (constRoots ? 0 : nRoots);
    if (Aig_ManCiNum(guard.aig) != expectCi || Aig_ManCoNum(guard.aig) != nLeaves + 1) return false;
    guard.cnf = compact ? Cnf_Derive(guard.aig, nLeaves + 1) : Cnf_DeriveSimple(guard.aig, nLeaves + 1);
    if (!guard.cnf) return false;
    guard.sat = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(guard.cnf, 1, 0));
    if (!guard.sat) {
      trivialUnsat = true;
      return true;
    }
    for (int b = 0; b < nLeaves; ++b) {
      int var = guard.cnf->pVarNums[Aig_ManCo(guard.aig, b)->Id];
      if (var < 0) return false;
      leafVars.push_back(var);
    }
    if (!constRoots) {
      for (int j = 0; j < nRoots; ++j) {
        int var = guard.cnf->pVarNums[Aig_ManCi(guard.aig, nCi + j)->Id];
        if (var < 0) return false;
        rootVars.push_back(var);
      }
    }
    diffVar = guard.cnf->pVarNums[Aig_ManCo(guard.aig, nLeaves)->Id];
    if (diffVar < 0) return false;
    return true;
  }

  // l_False: no input with this leaf pattern makes a PO differ. l_True: one does.
  // l_Undef: the conflict limit ran out.
  int Solve(unsigned u, int rootPattern, int conflictLimit) {
    if (trivialUnsat) return l_False;
    std::vector<int> lits;
    lits.reserve(static_cast<size_t>(nLeaves + nRoots + 1));
    for (int b = 0; b < nLeaves; ++b) {
      lits.push_back(Abc_Var2Lit(leafVars[b], MsbBit(u, b, nLeaves) ? 0 : 1));
    }
    if (!constRoots && rootPattern >= 0) {
      for (int j = 0; j < nRoots; ++j) {
        unsigned pattern = static_cast<unsigned>(rootPattern);
        lits.push_back(Abc_Var2Lit(rootVars[j], MsbBit(pattern, j, nRoots) ? 0 : 1));
      }
    }
    lits.push_back(Abc_Var2Lit(diffVar, 0));
    return sat_solver_solve(guard.sat, lits.data(), lits.data() + lits.size(), conflictLimit, 0, 0, 0);
  }
};

// Satisfiability of one leaf pattern, on the fanin of the leaves only.
struct LeafSat {
  SatGuard guard;
  int nLeaves;
  bool trivialUnsat;
  std::vector<int> leafVars;

  LeafSat() : nLeaves(0), trivialUnsat(false) {}

  bool Build(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order, const Cut& leaves) {
    nLeaves = static_cast<int>(leaves.size());
    int nObjs = Abc_NtkObjNumMax(pNtk);
    std::vector<char> inCone(nObjs, 0);
    for (int leaf : leaves) MarkCone(pNtk, leaf, nullptr, inCone);

    guard.ntk = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    Abc_Aig_t* pMan = static_cast<Abc_Aig_t*>(guard.ntk->pManFunc);
    std::vector<Abc_Obj_t*> map(nObjs, nullptr);
    int constId = Abc_ObjId(Abc_AigConst1(pNtk));
    map[constId] = Abc_AigConst1(guard.ntk);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      if (!inCone[id]) continue;
      map[id] = Abc_NtkCreatePi(guard.ntk);
    }
    for (Abc_Obj_t* pAnd : order) {
      int id = Abc_ObjId(pAnd);
      if (!inCone[id]) continue;
      Abc_Obj_t* p0 = MappedChild(map, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
      Abc_Obj_t* p1 = MappedChild(map, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
      if (!p0 || !p1) return false;
      map[id] = Abc_AigAnd(pMan, p0, p1);
    }
    for (int leaf : leaves) {
      if (!map[leaf]) return false;
      Abc_ObjAddFanin(Abc_NtkCreatePo(guard.ntk), map[leaf]);
    }
    guard.aig = Abc_NtkToDar(guard.ntk, 0, 0);
    if (!guard.aig) return false;
    if (Aig_ManCoNum(guard.aig) != nLeaves) return false;
    guard.cnf = Cnf_DeriveSimple(guard.aig, nLeaves);
    if (!guard.cnf) return false;
    guard.sat = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(guard.cnf, 1, 0));
    if (!guard.sat) {
      trivialUnsat = true;
      return true;
    }
    for (int b = 0; b < nLeaves; ++b) {
      int var = guard.cnf->pVarNums[Aig_ManCo(guard.aig, b)->Id];
      if (var < 0) return false;
      leafVars.push_back(var);
    }
    return true;
  }

  int Query(unsigned u) {
    if (trivialUnsat) return l_False;
    std::vector<int> lits(nLeaves);
    for (int b = 0; b < nLeaves; ++b) {
      lits[b] = Abc_Var2Lit(leafVars[b], MsbBit(u, b, nLeaves) ? 0 : 1);
    }
    return sat_solver_solve(guard.sat, lits.data(), lits.data() + lits.size(), 0, 0, 0, 0);
  }
};

// Proves a forcing by tying the leaves and the roots to constants and keeping only the logic
// that can still reach a primary output. UNSAT (and a constant-0 diff) is exact: no input
// assignment makes a PO change. A constant-1 diff is exact the other way. A satisfiable
// residual can use an input that does not really produce the leaf pattern, so it is not used.
int EvalForce(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order, const Cut& roots,
              const Cut& leaves, unsigned u, unsigned natural, unsigned c) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int n = static_cast<int>(leaves.size());
  int m = static_cast<int>(roots.size());
  std::vector<char> isLeaf(nObjs, 0);
  std::vector<char> isRoot(nObjs, 0);
  for (int leaf : leaves) isLeaf[leaf] = 1;
  for (int root : roots) isRoot[root] = 1;
  std::vector<char> inTfo(nObjs, 0);
  std::vector<int> tfo = roots;
  for (int root : roots) inTfo[root] = 1;
  for (size_t q = 0; q < tfo.size(); ++q) {
    Abc_Obj_t* pCur = Abc_NtkObj(pNtk, tfo[q]);
    Abc_Obj_t* pFanout;
    int j;
    Abc_ObjForEachFanout(pCur, pFanout, j) {
      if (!Abc_AigNodeIsAnd(pFanout)) continue;
      int id = Abc_ObjId(pFanout);
      if (inTfo[id]) continue;
      inTfo[id] = 1;
      tfo.push_back(id);
    }
  }
  std::vector<char> need(nObjs, 0);
  std::vector<int> stack = tfo;
  for (int id : tfo) need[id] = 1;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (isLeaf[id] || isRoot[id]) continue;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (!pObj || !Abc_AigNodeIsAnd(pObj)) continue;
    for (int k = 0; k < 2; ++k) {
      int fanin = Abc_ObjId(Abc_ObjFanin(pObj, k));
      if (isLeaf[fanin] || isRoot[fanin] || need[fanin]) continue;
      need[fanin] = 1;
      stack.push_back(fanin);
    }
  }

  SatGuard guard;
  guard.ntk = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = static_cast<Abc_Aig_t*>(guard.ntk->pManFunc);
  std::vector<Abc_Obj_t*> mapC(nObjs, nullptr);
  std::vector<Abc_Obj_t*> mapC2(nObjs, nullptr);
  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  mapC[constId] = Abc_AigConst1(guard.ntk);
  mapC2[constId] = Abc_AigConst1(guard.ntk);
  auto tie = [&](int id, unsigned pattern, int width, int index, bool forced) {
    int bit = MsbBit(pattern, index, width);
    Abc_Obj_t* value = Abc_ObjNotCond(Abc_AigConst1(guard.ntk), bit ? 0 : 1);
    if (forced) {
      mapC2[id] = value;
    } else {
      mapC[id] = value;
      mapC2[id] = value;
    }
  };
  for (int b = 0; b < n; ++b) tie(leaves[b], u, n, b, false);
  for (int j = 0; j < m; ++j) {
    tie(roots[j], natural, m, j, false);
    int bit = MsbBit(c, j, m);
    mapC2[roots[j]] = Abc_ObjNotCond(Abc_AigConst1(guard.ntk), bit ? 0 : 1);
  }
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (!need[id] || isLeaf[id] || isRoot[id]) continue;
    Abc_Obj_t* pPi = Abc_NtkCreatePi(guard.ntk);
    mapC[id] = pPi;
    mapC2[id] = pPi;
  }
  for (Abc_Obj_t* pAnd : order) {
    int id = Abc_ObjId(pAnd);
    if (!need[id] || isLeaf[id] || isRoot[id]) continue;
    Abc_Obj_t* p0 = MappedChild(mapC, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
    Abc_Obj_t* p1 = MappedChild(mapC, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
    if (!p0 || !p1) return -1;
    mapC[id] = Abc_AigAnd(pMan, p0, p1);
    if (!inTfo[id]) {
      mapC2[id] = mapC[id];
      continue;
    }
    Abc_Obj_t* q0 = MappedChild(mapC2, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
    Abc_Obj_t* q1 = MappedChild(mapC2, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
    if (!q0 || !q1) return -1;
    mapC2[id] = Abc_AigAnd(pMan, q0, q1);
  }

  bool any = false;
  Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(guard.ntk));
  Abc_NtkForEachPo(pNtk, pObj, i) {
    int drv = Abc_ObjId(Abc_ObjFanin0(pObj));
    if (drv < 0 || drv >= nObjs || !inTfo[drv]) continue;
    if (!mapC[drv] || !mapC2[drv]) return -1;
    Abc_Obj_t* pC = Abc_ObjNotCond(mapC[drv], Abc_ObjFaninC0(pObj));
    Abc_Obj_t* pC2 = Abc_ObjNotCond(mapC2[drv], Abc_ObjFaninC0(pObj));
    Abc_Obj_t* pXor = Abc_AigXor(pMan, pC, pC2);
    pMu = any ? Abc_AigOr(pMan, pMu, pXor) : pXor;
    any = true;
  }
  if (!any || (Abc_AigNodeIsConst(Abc_ObjRegular(pMu)) && Abc_ObjIsComplement(pMu))) return 1;
  if (Abc_AigNodeIsConst(Abc_ObjRegular(pMu)) && !Abc_ObjIsComplement(pMu)) return 0;

  // Postorder of the diff's AND cone. Constant-folded nodes outside it are not copied.
  std::vector<Abc_Obj_t*> support;
  int nMiter = Abc_NtkObjNumMax(guard.ntk);
  std::vector<char> color(nMiter, 0);
  std::vector<char> used(nMiter, 0);
  used[Abc_ObjId(Abc_ObjRegular(pMu))] = 1;
  struct Frame {
    Abc_Obj_t* node;
    bool kids;
  };
  std::vector<Frame> frames(1, Frame{Abc_ObjRegular(pMu), false});
  while (!frames.empty()) {
    Frame frame = frames.back();
    frames.pop_back();
    if (!Abc_AigNodeIsAnd(frame.node)) continue;
    int id = Abc_ObjId(frame.node);
    if (frame.kids) {
      support.push_back(frame.node);
      color[id] = 2;
      continue;
    }
    if (color[id]) continue;
    color[id] = 1;
    frames.push_back(Frame{frame.node, true});
    for (int k = 0; k < 2; ++k) {
      Abc_Obj_t* pFan = Abc_ObjRegular(Abc_ObjFanin(frame.node, k));
      int fanId = Abc_ObjId(pFan);
      used[fanId] = 1;
      if (!Abc_AigNodeIsAnd(pFan) || color[fanId]) continue;
      frames.push_back(Frame{pFan, false});
    }
  }
  Abc_Ntk_t* clean = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pClean = static_cast<Abc_Aig_t*>(clean->pManFunc);
  std::vector<Abc_Obj_t*> image(Abc_NtkObjNumMax(guard.ntk), nullptr);
  int srcConst = Abc_ObjId(Abc_AigConst1(guard.ntk));
  image[srcConst] = Abc_AigConst1(clean);
  Abc_NtkForEachCi(guard.ntk, pObj, i) {
    if (!used[Abc_ObjId(pObj)]) continue;
    image[Abc_ObjId(pObj)] = Abc_NtkCreatePi(clean);
  }
  for (Abc_Obj_t* pAnd : support) {
    int id = Abc_ObjId(pAnd);
    Abc_Obj_t* p0 = MappedChild(image, Abc_ObjFanin0(pAnd), Abc_ObjFaninC0(pAnd));
    Abc_Obj_t* p1 = MappedChild(image, Abc_ObjFanin1(pAnd), Abc_ObjFaninC1(pAnd));
    if (!p0 || !p1) {
      Abc_NtkDelete(clean);
      return -1;
    }
    image[id] = Abc_AigAnd(pClean, p0, p1);
  }
  Abc_Obj_t* pOut = MappedChild(image, pMu, Abc_ObjIsComplement(pMu));
  if (!pOut) {
    Abc_NtkDelete(clean);
    return -1;
  }
  if (Abc_AigNodeIsConst(Abc_ObjRegular(pOut))) {
    int answer = Abc_ObjIsComplement(pOut) ? 1 : 0;
    Abc_NtkDelete(clean);
    return answer;
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(clean), pOut);
  Abc_NtkDelete(guard.ntk);
  guard.ntk = clean;
  guard.aig = Abc_NtkToDar(guard.ntk, 0, 0);
  if (!guard.aig) return -1;
  guard.cnf = Cnf_DeriveSimple(guard.aig, 1);
  if (!guard.cnf) return -1;
  guard.sat = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(guard.cnf, 1, 0));
  if (!guard.sat) return 1;
  int var = guard.cnf->pVarNums[Aig_ManCo(guard.aig, 0)->Id];
  if (var < 0) return -1;
  int lit = Abc_Var2Lit(var, 0);
  int status = sat_solver_solve(guard.sat, &lit, &lit + 1, kEvalConflicts, 0, 0, 0);
  if (status == l_False) return 1;
  return -1;
}

// One SAT solver for the roots whose value actually changes. Nodes are proved equal to their
// copies from the cut upward. 1 means every copied node is equal, so no primary output can
// change. 0 means a primary output does change. -1 means the budget ran out; the caller then
// uses the exact miter instead of guessing the bit.
struct EqSweep {
  Abc_Ntk_t* ntk;
  const std::vector<Abc_Obj_t*>* order;
  Cut roots;
  Cut leaves;
  sat_solver* sat;
  int nObjs;
  int mu;
  int nVars;
  unsigned flip;
  unsigned seenU;
  std::vector<char> inTfo;
  std::vector<char> isRoot;
  std::vector<int> pos;
  std::map<int, int> poXor;
  std::vector<char> seenDiff;
  std::vector<char> witness;
  std::vector<uint64_t> wordOrig;
  std::vector<uint64_t> wordForced;
  uint64_t rng;

  EqSweep(Abc_Ntk_t* network, const std::vector<Abc_Obj_t*>& topo, const Cut& rootSet,
          const Cut& leafSet, unsigned flipped)
      : ntk(network),
        order(&topo),
        roots(rootSet),
        leaves(leafSet),
        sat(sat_solver_new()),
        nObjs(Abc_NtkObjNumMax(network)),
        mu(2 * nObjs),
        nVars(mu + 1 + Abc_NtkPoNum(network)),
        flip(flipped),
        seenU(~0u),
        inTfo(nObjs, 0),
        isRoot(nObjs, 0),
        pos(nObjs, -1),
        rng(0x12345678ull) {
    int m = static_cast<int>(roots.size());
    for (int j = 0; j < m; ++j) {
      isRoot[roots[j]] = 1;
      if ((flip >> (m - 1 - j)) & 1u) inTfo[roots[j]] = 1;
    }
    sat_solver_setnvars(sat, nVars);
    sat_solver_add_const(sat, Abc_ObjId(Abc_AigConst1(ntk)), 0);
    for (size_t index = 0; index < order->size(); ++index) {
      Abc_Obj_t* node = (*order)[index];
      int id = Abc_ObjId(node);
      int fan0 = Abc_ObjFaninId0(node);
      int fan1 = Abc_ObjFaninId1(node);
      int comp0 = Abc_ObjFaninC0(node);
      int comp1 = Abc_ObjFaninC1(node);
      pos[id] = static_cast<int>(index);
      sat_solver_add_and(sat, id, fan0, fan1, comp0, comp1, 0);
      if (inTfo[id] || isRoot[id] || !(inTfo[fan0] || inTfo[fan1])) continue;
      inTfo[id] = 1;
      sat_solver_add_and(sat, nObjs + id, CopyOf(fan0), CopyOf(fan1), comp0, comp1, 0);
    }
    std::vector<lit> differ{Abc_Var2Lit(mu, 1)};
    Abc_Obj_t* po;
    int i;
    Abc_NtkForEachPo(ntk, po, i) {
      int driver = Abc_ObjFaninId0(po);
      if (!inTfo[driver]) continue;
      sat_solver_add_xor(sat, mu + 1 + i, driver, nObjs + driver, 0);
      poXor[driver] = mu + 1 + i;
      differ.push_back(Abc_Var2Lit(mu + 1 + i, 0));
    }
    sat_solver_addclause(sat, differ.data(), differ.data() + differ.size());
    sat_solver_simplify(sat);
    sat_solver_bookmark(sat);
  }

  EqSweep(const EqSweep&) = delete;
  EqSweep& operator=(const EqSweep&) = delete;

  ~EqSweep() {
    if (sat) sat_solver_delete(sat);
  }

  int CopyOf(int id) const { return inTfo[id] ? nObjs + id : id; }

  uint64_t NextRand() {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
  }

  void ReadModel(std::vector<char>& assign) const {
    assign.clear();
    Abc_Obj_t* pi;
    int i;
    Abc_NtkForEachPi(ntk, pi, i) assign.push_back(static_cast<char>(sat_solver_var_value(sat, Abc_ObjId(pi))));
  }

  // Bit 0 is the model. The other bits are nearby inputs. A primary-output difference counts
  // only for bits that still produce this leaf pattern.
  bool Observe(const std::vector<char>& assign, unsigned u, unsigned c) {
    int n = static_cast<int>(leaves.size());
    int m = static_cast<int>(roots.size());
    int nPi = static_cast<int>(assign.size());
    if (static_cast<int>(wordOrig.size()) < nObjs) {
      wordOrig.assign(nObjs, 0);
      wordForced.assign(nObjs, 0);
    }
    wordOrig[Abc_ObjId(Abc_AigConst1(ntk))] = ~0ull;
    for (int i = 0; i < nPi; ++i) {
      uint64_t noise = NextRand();
      uint64_t word = assign[i] ? ~0ull : 0ull;
      word ^= noise << 1;
      if (assign[i]) {
        word |= 1ull;
      } else {
        word &= ~1ull;
      }
      wordOrig[Abc_ObjId(Abc_NtkPi(ntk, i))] = word;
    }
    for (int j = 0; j < m; ++j) wordForced[roots[j]] = MsbBit(c, j, m) ? ~0ull : 0ull;
    auto read = [](uint64_t value, int complemented) { return complemented ? ~value : value; };
    for (Abc_Obj_t* node : *order) {
      int id = Abc_ObjId(node);
      int fan0 = Abc_ObjFaninId0(node);
      int fan1 = Abc_ObjFaninId1(node);
      wordOrig[id] = read(wordOrig[fan0], Abc_ObjFaninC0(node)) & read(wordOrig[fan1], Abc_ObjFaninC1(node));
      if (inTfo[id] && !isRoot[id]) {
        uint64_t left = read(inTfo[fan0] ? wordForced[fan0] : wordOrig[fan0], Abc_ObjFaninC0(node));
        uint64_t right = read(inTfo[fan1] ? wordForced[fan1] : wordOrig[fan1], Abc_ObjFaninC1(node));
        wordForced[id] = left & right;
      }
    }
    uint64_t sameLeaf = ~0ull;
    for (int j = 0; j < n; ++j) {
      uint64_t value = wordOrig[leaves[j]];
      sameLeaf &= MsbBit(u, j, n) ? value : ~value;
    }
    for (Abc_Obj_t* node : *order) {
      int id = Abc_ObjId(node);
      if (inTfo[id] && ((wordOrig[id] ^ wordForced[id]) & sameLeaf)) seenDiff[id] = 1;
    }
    Abc_Obj_t* po;
    int i;
    Abc_NtkForEachPo(ntk, po, i) {
      int driver = Abc_ObjFaninId0(po);
      if (!inTfo[driver]) continue;
      if ((wordOrig[driver] ^ wordForced[driver]) & sameLeaf) return true;
    }
    return false;
  }

  // maxLim is the largest per-node conflict budget. Past it the query is left undecided.
  int Query(unsigned u, unsigned natural, unsigned c, int maxLim) {
    int n = static_cast<int>(leaves.size());
    int m = static_cast<int>(roots.size());
    std::vector<lit> assume;
    assume.reserve(static_cast<size_t>(n + 2 * m + 2));
    for (int j = 0; j < n; ++j) assume.push_back(Abc_Var2Lit(leaves[j], MsbBit(u, j, n) ? 0 : 1));
    for (int j = 0; j < m; ++j) {
      assume.push_back(Abc_Var2Lit(roots[j], MsbBit(natural, j, m) ? 0 : 1));
      assume.push_back(Abc_Var2Lit(nObjs + roots[j], MsbBit(c, j, m) ? 0 : 1));
    }
    if (u != seenU) {
      seenU = u;
      witness.clear();
      if (sat_solver_solve(sat, assume.data(), assume.data() + assume.size(), 500, 0, 0, 0) == l_True) {
        ReadModel(witness);
        std::vector<lit> polarity;
        polarity.reserve(static_cast<size_t>(nObjs) * 2);
        for (int id = 0; id < nObjs; ++id) {
          int value = sat_solver_var_value(sat, id);
          polarity.push_back(Abc_Var2Lit(id, !value));
          polarity.push_back(Abc_Var2Lit(nObjs + id, !value));
        }
        sat_solver_set_literal_polarity(sat, polarity.data(), static_cast<int>(polarity.size()));
      }
    }
    assume.push_back(Abc_Var2Lit(mu, 0));
    int direct = sat_solver_solve(sat, assume.data(), assume.data() + assume.size(), 1, 0, 0, 0);
    assume.pop_back();
    if (direct == l_False) return 1;
    if (direct == l_True) return 0;

    int act = nVars++;
    sat_solver_setnvars(sat, nVars);
    assume.push_back(Abc_Var2Lit(act, 0));
    auto equal = [&](int id) {
      lit clause1[3] = {Abc_Var2Lit(act, 1), Abc_Var2Lit(id, 1), Abc_Var2Lit(nObjs + id, 0)};
      lit clause2[3] = {Abc_Var2Lit(act, 1), Abc_Var2Lit(id, 0), Abc_Var2Lit(nObjs + id, 1)};
      sat_solver_addclause(sat, clause1, clause1 + 3);
      sat_solver_addclause(sat, clause2, clause2 + 3);
    };
    auto spread = [&](Abc_Obj_t* node) {
      bool drivesPo = false;
      Abc_Obj_t* fanout;
      int j;
      Abc_ObjForEachFanout(node, fanout, j) {
        if (Abc_ObjIsPo(fanout)) {
          drivesPo = true;
        } else {
          int at = pos[Abc_ObjId(fanout)];
          if (at >= 0) workNote.insert(at);
        }
      }
      return drivesPo;
    };
    workNote.clear();
    int result = 1;
    seenDiff.assign(nObjs, 0);
    if (!witness.empty() && Observe(witness, u, c)) result = 0;
    for (int j = 0; j < m && result == 1; ++j) {
      if (((flip >> (m - 1 - j)) & 1u) && spread(Abc_NtkObj(ntk, roots[j]))) result = 0;
    }
    const std::set<int> start = workNote;
    std::vector<char> proved(nObjs, 0);
    for (int limit = 20; result == 1; limit *= 10) {
      bool open = false;
      int undecided = 0;
      workNote = start;
      int settled = 0;
      while (result == 1 && !workNote.empty()) {
        int at = *workNote.begin();
        workNote.erase(workNote.begin());
        for (; settled < at; ++settled) {
          int id = Abc_ObjId((*order)[settled]);
          if (inTfo[id] && !isRoot[id] && !proved[id]) {
            proved[id] = 1;
            equal(id);
          }
        }
        settled = at + 1;
        Abc_Obj_t* node = (*order)[at];
        int id = Abc_ObjId(node);
        if (isRoot[id] || proved[id]) continue;
        int res = seenDiff[id] ? l_True : l_False;
        bool drivesPo = false;
        Abc_Obj_t* fanout;
        int j;
        Abc_ObjForEachFanout(node, fanout, j) drivesPo = drivesPo || Abc_ObjIsPo(fanout);
        auto xorVar = poXor.find(id);
        bool oneCall = xorVar != poXor.end();
        for (int polarity = 0; polarity < 2 - oneCall && res != l_True; ++polarity) {
          if (oneCall) {
            assume.push_back(Abc_Var2Lit(xorVar->second, 0));
            assume.push_back(Abc_Var2Lit(xorVar->second, 0));
          } else {
            assume.push_back(Abc_Var2Lit(id, polarity));
            assume.push_back(Abc_Var2Lit(nObjs + id, !polarity));
          }
          int budget = drivesPo ? std::max(100000, 20 * limit) : limit;
          int status = sat_solver_solve(sat, assume.data(), assume.data() + assume.size(), budget, 0, 0, 0);
          undecided += status == l_Undef;
          assume.pop_back();
          assume.pop_back();
          if (status != l_False) res = status;
          if (status != l_True) continue;
          std::vector<char> model;
          ReadModel(model);
          if (Observe(model, u, c)) result = 0;
        }
        if (res == l_False) {
          proved[id] = 1;
          equal(id);
          continue;
        }
        if (result == 1 && spread(node)) open = true;
        if (undecided > 10) {
          open = true;
          break;
        }
      }
      if (result == 1 && open) {
        if (limit >= maxLim) result = -1;
      } else {
        break;
      }
    }
    sat_solver_rollback(sat);
    nVars = act;
    seenU = ~0u;
    return result;
  }

  std::set<int> workNote;
};

struct SweepSet {
  Abc_Ntk_t* ntk;
  const std::vector<Abc_Obj_t*>* order;
  Cut roots;
  Cut leaves;
  std::map<unsigned, std::unique_ptr<EqSweep>> byFlip;

  SweepSet(Abc_Ntk_t* network, const std::vector<Abc_Obj_t*>& topo, const Cut& rootSet, const Cut& leafSet)
      : ntk(network), order(&topo), roots(rootSet), leaves(leafSet) {}

  int Query(unsigned u, unsigned natural, unsigned c) {
    unsigned flipped = natural ^ c;
    std::unique_ptr<EqSweep>& sweep = byFlip[flipped];
    if (!sweep) sweep.reset(new EqSweep(ntk, *order, roots, leaves, flipped));
    return sweep->Query(u, natural, c, 2000);
  }
};

// Every bit that is set has a proof: the pattern is the natural root value, no sample and no
// SAT call found a primary-output change, or the leaf pattern itself is unreachable.
bool FillMasks(Abc_Ntk_t* pNtk, const std::vector<Abc_Obj_t*>& order, WordSim& sim, const Cut& roots,
               const Cut& leaves, std::vector<uint32_t>& masks) {
  int n = static_cast<int>(leaves.size());
  int m = static_cast<int>(roots.size());
  if (n > 16 || m > 4 || m < 1) return false;
  unsigned nPat = 1u << n;
  unsigned nRoot = 1u << m;
  uint32_t full = AllMask(m);
  masks.assign(nPat, full);
  if (!sim.AffectsPo(roots)) return true;

  std::vector<unsigned> natural(nPat, 0);
  for (unsigned u = 0; u < nPat; ++u) {
    unsigned gateBit = 0;
    bool fast = m == 1 && GateBit(pNtk, roots[0], leaves, u, &gateBit);
    natural[u] = fast ? gateBit : NaturalPattern(pNtk, order, roots, leaves, u);
  }
  std::vector<char> seen(nPat, 0);
  std::vector<uint32_t> forbidden(nPat, 0);
  sim.Refute(order, roots, leaves, natural, seen, forbidden);

  std::vector<signed char> producible(nPat, -1);
  bool needReach = false;
  for (unsigned u = 0; u < nPat; ++u) {
    if (seen[u]) {
      producible[u] = 1;
      continue;
    }
    int known = LeafPatternStatus(pNtk, leaves, u);
    if (known == 0) {
      producible[u] = 0;
    } else if (known == 1) {
      producible[u] = 1;
    } else {
      needReach = true;
    }
  }
  if (needReach) {
    LeafSat reach;
    if (!reach.Build(pNtk, order, leaves)) return false;
    for (unsigned u = 0; u < nPat; ++u) {
      if (producible[u] >= 0) continue;
      int status = reach.Query(u);
      if (status == l_False) {
        producible[u] = 0;
      } else if (status == l_True) {
        producible[u] = 1;
      } else {
        return false;
      }
    }
  }

  struct Pending {
    unsigned u;
    unsigned c;
  };
  std::vector<Pending> pending;
  for (unsigned u = 0; u < nPat; ++u) {
    if (!producible[u]) {
      masks[u] = full;
      continue;
    }
    uint32_t mask = 1u << natural[u];
    for (unsigned c = 0; c < nRoot; ++c) {
      if (c == natural[u]) continue;
      if ((forbidden[u] & (1u << c)) != 0) continue;
      pending.push_back(Pending{u, c});
    }
    masks[u] = mask;
  }
  if (pending.empty()) return true;

  std::vector<Pending> rest;
  for (const Pending& query : pending) {
    int decided = EvalForce(pNtk, order, roots, leaves, query.u, natural[query.u], query.c);
    if (decided == 1) {
      masks[query.u] |= 1u << query.c;
    } else if (decided != 0) {
      rest.push_back(query);
    }
  }
  if (rest.empty()) return true;

  SweepSet sweeps(pNtk, order, roots, leaves);
  std::vector<Pending> still;
  for (const Pending& query : rest) {
    int decided = sweeps.Query(query.u, natural[query.u], query.c);
    if (decided == 1) {
      masks[query.u] |= 1u << query.c;
    } else if (decided != 0) {
      still.push_back(query);
    }
  }
  if (still.empty()) return true;

  FlexMiter shared;
  if (!shared.Build(pNtk, order, roots, leaves, -1, false)) return false;
  std::vector<FlexMiter> constants(nRoot);
  std::vector<char> built(nRoot, 0);
  for (const Pending& query : still) {
    int status = shared.trivialUnsat ? l_False : shared.Solve(query.u, static_cast<int>(query.c), kForceConflictLimit);
    if (status == l_Undef) {
      if (!built[query.c]) {
        if (!constants[query.c].Build(pNtk, order, roots, leaves, static_cast<int>(query.c), false)) {
          return false;
        }
        built[query.c] = 1;
      }
      status = constants[query.c].trivialUnsat ? l_False : constants[query.c].Solve(query.u, -1, 0);
    }
    if (status == l_False) {
      masks[query.u] |= 1u << query.c;
    } else if (status != l_True) {
      return false;
    }
  }
  return true;
}

void PrintCut(const Cut& roots, const Cut& leaves, const std::vector<uint32_t>& masks) {
  for (size_t i = 0; i < roots.size(); ++i) printf("%s%d", i ? " " : "", roots[i]);
  printf(": ");
  for (size_t i = 0; i < leaves.size(); ++i) printf("%s%d", i ? " " : "", leaves[i]);
  printf(": ");
  for (size_t i = 0; i < masks.size(); ++i) printf("%s%X", i ? " " : "", masks[i]);
  printf("\n");
}

// The extra root is an interior node of the base cut, so its bit does not change any
// primary output. Both root lists are sorted and the base roots appear in order.
std::vector<uint32_t> ExpandMasks(const Cut& baseRoots, const std::vector<uint32_t>& baseMasks,
                                  const Cut& largerRoots) {
  int baseCount = static_cast<int>(baseRoots.size());
  int count = static_cast<int>(largerRoots.size());
  std::vector<uint32_t> expanded;
  expanded.reserve(baseMasks.size());
  for (uint32_t base : baseMasks) {
    uint32_t mask = 0;
    for (unsigned pattern = 0; pattern < (1u << count); ++pattern) {
      unsigned reduced = 0;
      int matched = 0;
      for (int j = 0; j < count; ++j) {
        if (matched < baseCount && largerRoots[j] == baseRoots[matched]) {
          reduced |= ((pattern >> (count - 1 - j)) & 1u) << (baseCount - 1 - matched);
          ++matched;
        }
      }
      if ((base >> reduced) & 1u) mask |= 1u << pattern;
    }
    expanded.push_back(mask);
  }
  return expanded;
}

int RunKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  std::vector<std::vector<Cut>> cuts;
  Lsv_EnumerateKFeasibleCuts(pNtk, k, cuts);
  std::vector<KlCut> bases = SearchBaseCuts(pNtk, k, l, cuts);
  if (bases.empty()) return 0;

  std::vector<Abc_Obj_t*> order = TopoAnds(pNtk);
  WordSim sim;
  sim.Build(pNtk, order);
  struct Line {
    int base;
    Cut roots;
  };
  std::vector<Line> lines;
  std::set<std::pair<Cut, Cut>> seenLine;
  for (int i = 0; i < static_cast<int>(bases.size()); ++i) {
    auto addLine = [&](Cut roots) {
      std::sort(roots.begin(), roots.end());
      if (!seenLine.insert({roots, bases[i].leaves}).second) return;
      lines.push_back(Line{i, std::move(roots)});
    };
    addLine(bases[i].roots);
    Cut interior;
    for (int node : bases[i].region) {
      if (!std::binary_search(bases[i].roots.begin(), bases[i].roots.end(), node)) {
        interior.push_back(node);
      }
    }
    Cut extra;
    std::function<void(size_t)> choose = [&](size_t at) {
      if (!extra.empty()) {
        Cut roots = bases[i].roots;
        roots.insert(roots.end(), extra.begin(), extra.end());
        addLine(std::move(roots));
      }
      if (bases[i].roots.size() + extra.size() >= static_cast<size_t>(l)) return;
      for (size_t t = at; t < interior.size(); ++t) {
        extra.push_back(interior[t]);
        choose(t + 1);
        extra.pop_back();
      }
    };
    choose(0);
  }
  std::vector<std::vector<uint32_t>> baseMasks(bases.size());
  std::vector<char> proved(bases.size(), 0);
  std::vector<std::vector<uint32_t>> lineMasks(lines.size());
  for (size_t i = 0; i < lines.size(); ++i) {
    int base = lines[i].base;
    if (!proved[base]) {
      if (!FillMasks(pNtk, order, sim, bases[base].roots, bases[base].leaves, baseMasks[base])) {
        Abc_Print(-1, "lsv_kl_flex: failed to compute flexibility.\n");
        return 1;
      }
      proved[base] = 1;
    }
    if (lines[i].roots == bases[base].roots) {
      lineMasks[i] = baseMasks[base];
    } else {
      lineMasks[i] = ExpandMasks(bases[base].roots, baseMasks[base], lines[i].roots);
    }
  }
  for (size_t i = 0; i < lines.size(); ++i) {
    PrintCut(lines[i].roots, bases[lines[i].base].leaves, lineMasks[i]);
  }
  return 0;
}
}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  int c;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
    switch (c) {
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) goto usage;
  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 2 || k > 6) {
      Abc_Print(-1, "k must be between 2 and 6.\n");
      return 1;
    }
    if (l < 1 || l > 4) {
      Abc_Print(-1, "l must be between 1 and 4.\n");
      return 1;
    }
    Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "Network is not an AIG. Please run \"strash\".\n");
      return 1;
    }
    return RunKlFlex(pNtk, k, l);
  }

usage:
  Abc_Print(-2, "usage: lsv_kl_flex <k> <l> [-h]\n");
  Abc_Print(-2, "\t        print maximum KL-cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : leaf bound (2-6)\n");
  Abc_Print(-2, "\t<l>   : root bound (1-4)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
