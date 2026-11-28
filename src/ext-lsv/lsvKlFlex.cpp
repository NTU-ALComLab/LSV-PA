// PA2: lsv_kl_flex <k> <l>
//
// Approach
//  * A KL cut (U,V) is characterised by its region R = V u I (the nodes inside
//    the cut). Given an arbitrary non-empty set R of AND nodes:
//      U(R)    = fanins of R-nodes that are not in R          (leaves)
//      Vreq(R) = R-nodes that drive a PO, have a fanout outside R, or have no
//                fanout inside R                              (required roots)
//    (U,V) is a KL cut with region R  <=>  Vreq(R) subset V subset R, |V| <= l,
//    |U| <= k, and every leaf has a path to a PI avoiding the other leaves.
//    The size of the cut is |R|.
//  * Connected regions are enumerated as unions of at most l cones
//    cone(t, c) (t a node, c one of its non-dominated k-feasible cuts), each
//    new cone containing a fanout of the current region. Partial regions
//    that provably cannot reach the best size found so far are pruned.
//  * Disconnected regions are unions of disjoint, non-adjacent connected
//    regions ("blocks"); maximum ones are found by branch and bound.
//  * Flexibility: roots whose every path to a PO passes another root are
//    unobservable and completely free, so only the observable roots are
//    analysed (once per region and observable subset). Bit-parallel
//    simulation (exhaustive when the PI support is small) decides most
//    (u, c) pairs; the rest is resolved by SAT on a miter CNF built directly
//    from the AIG, with assumptions for U, the forced root values p and mu.

#include <vector>
#include <algorithm>
#include <unordered_set>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <map>
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "sat/bsat/satSolver.h"

// The hot loops below test leaf signatures with popcount. ABC is compiled
// without -mpopcnt, so enable the instruction for this file only (every
// x86-64 CPU since 2008 has it).
#if defined(__GNUC__) && !defined(__clang__) && (defined(__x86_64__) || defined(__i386__))
#pragma GCC target("popcnt")
#endif

namespace {

typedef std::vector<int> IntVec;

struct VecHash {
  size_t operator()(const IntVec& v) const {
    uint64_t h = 1469598103934665603ULL;
    for (int x : v) {
      h ^= (uint64_t)(uint32_t)x;
      h *= 1099511628211ULL;
      h ^= h >> 29;
    }
    return (size_t)h;
  }
};

// Set of 128-bit fingerprints of int vectors (open addressing). The region
// search only needs to know whether a state was seen before; storing a
// fingerprint instead of the state keeps the memory small. Two different
// states share a fingerprint with probability about n^2 / 2^129, i.e. less
// than 1e-18 even for 10^9 states.
class FingerprintSet {
 public:
  bool insert(const IntVec& v) {  // true if v was not in the set
    uint64_t a, b;
    Hash(v, a, b);
    if ((num + 1) * 2 > tab.size()) Grow();
    size_t mask = tab.size() - 1;
    for (size_t i = a & mask;; i = (i + 1) & mask) {
      Entry& e = tab[i];
      if (e.a == 0 && e.b == 0) { e.a = a; e.b = b; ++num; return true; }
      if (e.a == a && e.b == b) return false;
    }
  }

 private:
  struct Entry { uint64_t a = 0, b = 0; };
  std::vector<Entry> tab;
  size_t num = 0;
  static uint64_t Mix(uint64_t x) {
    x ^= x >> 30; x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27; x *= 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
  }
  static void Hash(const IntVec& v, uint64_t& a, uint64_t& b) {
    a = 0x243F6A8885A308D3ULL ^ v.size();
    b = 0x13198A2E03707344ULL + v.size();
    for (int x : v) {
      a = Mix(a ^ (uint32_t)x);
      b = Mix(b + (uint64_t)(uint32_t)x * 0x9E3779B97F4A7C15ULL + 0xA4093822299F31D0ULL);
    }
    if (a == 0 && b == 0) a = 1;  // (0, 0) marks an empty slot
  }
  void Grow() {
    std::vector<Entry> old;
    old.swap(tab);
    tab.assign(old.empty() ? 1024 : old.size() * 2, Entry());
    size_t mask = tab.size() - 1;
    for (const Entry& e : old) {
      if (e.a == 0 && e.b == 0) continue;
      size_t i = e.a & mask;
      while (tab[i].a != 0 || tab[i].b != 0) i = (i + 1) & mask;
      tab[i] = e;
    }
  }
};

// Stamp-based marker (O(1) clear).
struct Marker {
  std::vector<unsigned> s;
  unsigned cur = 0;
  void init(int n) { s.assign(n, 0); cur = 0; }
  void next() {
    if (++cur == 0) { std::fill(s.begin(), s.end(), 0); cur = 1; }
  }
  void set(int i) { s[i] = cur; }
  bool has(int i) const { return s[i] == cur; }
};

struct Net {
  int N = 0;
  std::vector<char> isAnd, isCi, drivesPo;
  IntVec f0, f1;
  std::vector<char> c0, c1;
  std::vector<IntVec> fanouts;  // AND-node fanouts
  IntVec topo;                  // AND nodes, topological order
  IntVec poDrivers;             // driver id of each CO
  int constId = -1;
};

static void BuildNet(Abc_Ntk_t* pNtk, Net& net) {
  int N = Abc_NtkObjNumMax(pNtk);
  net.N = N;
  net.isAnd.assign(N, 0);
  net.isCi.assign(N, 0);
  net.drivesPo.assign(N, 0);
  net.f0.assign(N, -1);
  net.f1.assign(N, -1);
  net.c0.assign(N, 0);
  net.c1.assign(N, 0);
  net.fanouts.assign(N, IntVec());
  Abc_Obj_t* pObj;
  int i;
  net.constId = Abc_ObjId(Abc_AigConst1(pNtk));
  Abc_NtkForEachCi(pNtk, pObj, i) net.isCi[Abc_ObjId(pObj)] = 1;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (Abc_ObjFaninNum(pObj) != 2) continue;
    net.isAnd[id] = 1;
    net.f0[id] = Abc_ObjFaninId0(pObj);
    net.f1[id] = Abc_ObjFaninId1(pObj);
    net.c0[id] = (char)Abc_ObjFaninC0(pObj);
    net.c1[id] = (char)Abc_ObjFaninC1(pObj);
  }
  for (int id = 0; id < N; ++id) {
    if (!net.isAnd[id]) continue;
    net.fanouts[net.f0[id]].push_back(id);
    if (net.f1[id] != net.f0[id]) net.fanouts[net.f1[id]].push_back(id);
  }
  Abc_NtkForEachCo(pNtk, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    net.poDrivers.push_back(d);
    net.drivesPo[d] = 1;
  }
  // topological order (iterative DFS)
  std::vector<char> state(N, 0);
  IntVec stack;
  for (int r = 0; r < N; ++r) {
    if (!net.isAnd[r] || state[r]) continue;
    stack.push_back(r);
    while (!stack.empty()) {
      int n = stack.back();
      if (state[n] == 0) {
        state[n] = 1;
        int a = net.f0[n], b = net.f1[n];
        if (net.isAnd[a] && !state[a]) stack.push_back(a);
        if (net.isAnd[b] && !state[b]) stack.push_back(b);
      } else {
        stack.pop_back();
        if (state[n] == 1) {
          state[n] = 2;
          net.topo.push_back(n);
        }
      }
    }
  }
}

// ---------------------------------------------------------------------------
// k-feasible cuts
// ---------------------------------------------------------------------------
static bool MergeCuts(const IntVec& a, const IntVec& b, int k, IntVec& res) {
  res.clear();
  size_t i = 0, j = 0;
  while (i < a.size() || j < b.size()) {
    int x;
    if (j == b.size() || (i < a.size() && a[i] < b[j])) x = a[i++];
    else if (i == a.size() || b[j] < a[i]) x = b[j++];
    else { x = a[i]; ++i; ++j; }
    res.push_back(x);
    if ((int)res.size() > k) return false;
  }
  return true;
}

// Dominated cuts (strict supersets of another cut of the same node) are
// dropped: they never occur as the cut of a top of a KL cut. If c' were a
// strict sub-cut of such a cut c, a leaf x in c \ c' is reached from the top
// inside the region and (K3) has a path to a PI avoiding the other leaves;
// together this is a path from the top to a PI avoiding c'. The same holds
// for the cuts of the fanins that the needed cuts are merged from.
static void EnumerateCuts(const Net& net, int k, std::vector<std::vector<IntVec>>& cuts) {
  cuts.assign(net.N, {});
  for (int id = 0; id < net.N; ++id)
    if (net.isCi[id]) cuts[id].push_back({id});
  IntVec tmp;
  std::vector<IntVec> cand;
  std::vector<uint64_t> sigs;
  for (int id : net.topo) {
    cand.clear();
    for (const auto& a : cuts[net.f0[id]])
      for (const auto& b : cuts[net.f1[id]])
        if (MergeCuts(a, b, k, tmp)) cand.push_back(tmp);
    std::sort(cand.begin(), cand.end(), [](const IntVec& a, const IntVec& b) {
      return a.size() != b.size() ? a.size() < b.size() : a < b;
    });
    cand.erase(std::unique(cand.begin(), cand.end()), cand.end());
    auto& nc = cuts[id];
    sigs.clear();
    for (auto& c : cand) {
      uint64_t sg = 0;
      for (int x : c) sg |= 1ULL << (x & 63);
      bool dom = false;
      for (size_t i = 0; i < nc.size() && nc[i].size() < c.size(); ++i)
        if ((sigs[i] & ~sg) == 0 &&
            std::includes(c.begin(), c.end(), nc[i].begin(), nc[i].end())) {
          dom = true;
          break;
        }
      if (dom) continue;
      nc.push_back(std::move(c));
      sigs.push_back(sg);
    }
    nc.push_back({id});  // trivial cut last
  }
}

// ---------------------------------------------------------------------------
// KL cut enumeration
// ---------------------------------------------------------------------------
struct Block {
  IntVec R, U, Vreq;
};

class KlEnum {
 public:
  KlEnum(const Net& net, int k, int l) : net(net), k(k), l(l) {
    mR.init(net.N);
    mR2.init(net.N);
    mU.init(net.N);
    mT.init(net.N);
    mItem.init(1);
    mPath.init(net.N);
  }

  void Run(std::vector<Block>& result) {
    BuildItems();
    EnumerateRegions();
    Combine(result);
  }

 private:
  const Net& net;
  int k, l;
  Marker mR, mR2, mU, mT, mItem, mPath;

  // items: distinct cones
  std::vector<IntVec> cones;
  IntVec coneTop;
  std::vector<IntVec> coneLeaves;  // external fanins of each cone
  // node -> items whose cone contains it, with the leaf signature of each
  // item stored in a separate array (the scan mostly reads signatures only)
  std::vector<IntVec> containItem;
  std::vector<std::vector<uint64_t>> containSig;
  static uint64_t SigBit(int id) {
    uint64_t h = (uint64_t)(uint32_t)id * 0x9E3779B97F4A7C15ULL;
    return 1ULL << (h >> 58);
  }

  std::vector<Block> blocks;
  int maxCone = 0;

  void BuildItems() {
    std::vector<std::vector<IntVec>> cuts;
    EnumerateCuts(net, k, cuts);
    containItem.assign(net.N, {});
    containSig.assign(net.N, {});
    IntVec stack, cone;
    for (int t : net.topo) {
      std::unordered_set<IntVec, VecHash> seen;
      for (const auto& c : cuts[t]) {
        if (c.size() == 1 && c[0] == t) continue;
        mU.next();
        for (int x : c) mU.set(x);
        mR.next();
        cone.clear();
        stack.assign(1, t);
        mR.set(t);
        while (!stack.empty()) {
          int n = stack.back();
          stack.pop_back();
          cone.push_back(n);
          int fs[2] = {net.f0[n], net.f1[n]};
          for (int f : fs) {
            if (mU.has(f) || mR.has(f)) continue;
            mR.set(f);
            stack.push_back(f);
          }
        }
        std::sort(cone.begin(), cone.end());
        if (!seen.insert(cone).second) continue;
        IntVec lv;
        ComputeLeaves(cone, mR, &lv);
        // the leaves of a top's cone are leaves of the whole cut, so they
        // must already satisfy (K3) on their own
        if (!PathCond(lv)) continue;
        int idx = (int)cones.size();
        cones.push_back(cone);
        coneTop.push_back(t);
        coneLeaves.push_back(std::move(lv));
        maxCone = std::max(maxCone, (int)cone.size());
        if ((int)cone.size() > best && VreqOk(cone)) best = (int)cone.size();
        uint64_t sig = 0;
        for (int x : coneLeaves.back()) sig |= SigBit(x);
        for (int n : cone) {
          containItem[n].push_back(idx);
          containSig[n].push_back(sig);
        }
      }
    }
    mItem.init((int)cones.size());
  }

  // External fanins of R (R marked in m). Returns false if more than k.
  bool ComputeLeaves(const IntVec& R, Marker& m, IntVec* U) {
    mU.next();
    int cnt = 0;
    if (U) U->clear();
    for (int n : R) {
      int fs[2] = {net.f0[n], net.f1[n]};
      for (int f : fs) {
        if (m.has(f) || mU.has(f)) continue;
        mU.set(f);
        if (++cnt > k) return false;
        if (U) U->push_back(f);
      }
    }
    if (U) std::sort(U->begin(), U->end());
    return true;
  }

  // every leaf has a path to a PI that avoids the other leaves
  bool PathCond(const IntVec& U) {
    IntVec stack;
    for (int u : U) {
      if (net.isCi[u]) continue;
      mPath.next();
      for (int x : U) mPath.set(x);
      bool found = false;
      stack.assign(1, u);
      while (!stack.empty() && !found) {
        int n = stack.back();
        stack.pop_back();
        int fs[2] = {net.f0[n], net.f1[n]};
        for (int f : fs) {
          if (mPath.has(f)) continue;
          mPath.set(f);
          if (net.isCi[f]) { found = true; break; }
          if (net.isAnd[f]) stack.push_back(f);
        }
      }
      if (!found) return false;
    }
    return true;
  }

  IntVec scanF;
  // |Vreq(R)| <= l ?
  bool VreqOk(const IntVec& R) {
    mR2.next();
    for (int n : R) mR2.set(n);
    int cnt = 0;
    for (int n : R) {
      bool inFo = false, outFo = false;
      for (int fo : net.fanouts[n]) (mR2.has(fo) ? inFo : outFo) = true;
      if ((!inFo || outFo || net.drivesPo[n]) && ++cnt > l) return false;
    }
    return true;
  }

  // Search state: region R plus a set D of non-top nodes of R declared to
  // stay roots in the final region. A state is encoded as R, -1, D.
  //
  // Completeness: let R* be a connected KL region and P a partial union of
  // cones of its tops reached so far. Let w be the smallest undeclared
  // non-top node of P with a fanout outside P (an "exit"). Either w stays a
  // root of R* (declare it), or all its fanouts lie in R*; then its smallest
  // external fanout f lies in the cone of some remaining top, which can be
  // added next. Only when P has no undeclared exit must all external
  // fanouts be considered.
  void EnumerateRegions() {
    FingerprintSet seenRegion, seenState;
    std::vector<IntVec> work;
    // largest cones are popped first, so that `best` grows early
    IntVec order(cones.size());
    for (size_t i = 0; i < order.size(); ++i) order[i] = (int)i;
    std::stable_sort(order.begin(), order.end(),
                     [&](int a, int b) { return cones[a].size() < cones[b].size(); });
    for (int i : order) {
      IntVec st = cones[i];
      st.push_back(-1);
      if (seenState.insert(st)) work.push_back(std::move(st));
    }

    IntVec R, D, U, Vreq, tops, Rn;
    while (!work.empty()) {
      IntVec st = std::move(work.back());
      work.pop_back();
      auto sep = std::find(st.begin(), st.end(), -1);
      R.assign(st.begin(), sep);
      D.assign(sep + 1, st.end());

      mR.next();
      for (int n : R) mR.set(n);
      ComputeLeaves(R, mR, &U);
      Vreq.clear();
      tops.clear();
      int fixedRoots = 0;  // non-top nodes that are roots for sure
      int wStar = -1;
      mT.next();
      for (int d : D) mT.set(d);  // temporarily mark declared nodes
      for (int n : R) {
        bool inFo = false, outFo = false;
        for (int fo : net.fanouts[n]) (mR.has(fo) ? inFo : outFo) = true;
        if (!inFo) tops.push_back(n);
        if (!inFo || outFo || net.drivesPo[n]) Vreq.push_back(n);
        if (!inFo) continue;
        if (net.drivesPo[n] || mT.has(n)) ++fixedRoots;
        else if (outFo && wStar < 0) wStar = n;  // R is sorted: smallest
      }
      int s = (int)tops.size();
      int sz = (int)R.size();
      // Bound: every root of a final cut contributes at most maxCone nodes
      // (a connected region is the union of the cones of its tops), and on
      // the canonical path to any region the tops and declared nodes stay
      // roots. A KL cut containing (a region grown from) R therefore has
      // at most sz + (l - s - fixedRoots) * maxCone nodes.
      if (sz + (l - s - fixedRoots) * maxCone < best) continue;
      if (seenRegion.insert(R)) {
        if ((int)Vreq.size() <= l && sz + (l - (int)Vreq.size()) * maxCone >= best &&
            PathCond(U)) {
          blocks.push_back({R, U, Vreq});
          best = std::max(best, sz);
        }
      }
      // every extension adds one more root
      if (s + 1 + fixedRoots > l) continue;
      bool last = (s + 1 == l);

      scanF.clear();
      if (wStar >= 0) {
        for (int fo : net.fanouts[wStar])
          if (!mR.has(fo)) { scanF.push_back(fo); break; }
        // branch: wStar stays a root
        if (s + 2 + fixedRoots <= l) {
          IntVec ns = R;
          ns.push_back(-1);
          IntVec nd = D;
          nd.insert(std::upper_bound(nd.begin(), nd.end(), wStar), wStar);
          ns.insert(ns.end(), nd.begin(), nd.end());
          if (seenState.insert(ns)) work.push_back(std::move(ns));
        }
      } else {
        for (int w : R)
          for (int f : net.fanouts[w])
            if (!mR.has(f)) scanF.push_back(f);
      }

      mT.next();
      for (int t : tops) mT.set(t);
      mU.next();
      uint64_t sigU = 0;
      for (int u : U) { mU.set(u); sigU |= SigBit(u); }
      int nU = (int)U.size();
      mItem.next();
      const int room = k - nU;
      for (int f : scanF) {
        const uint64_t* sigs = containSig[f].data();
        const int* items = containItem[f].data();
        const int nE = (int)containSig[f].size();
        for (int q = 0; q < nE; ++q) {
          // necessary: |U u coneLeaves| <= k (signature lower bound)
          if (__builtin_popcountll(sigs[q] & ~sigU) > room) continue;
          int it = items[q];
          if (mItem.has(it)) continue;
          mItem.set(it);
          if (mR.has(coneTop[it])) continue;
          const IntVec& cone = cones[it];
          // canonical extension: cone disjoint from U, leaves disjoint from R
          bool bad = false;
          int cnt = nU;
          for (int x : coneLeaves[it]) {
            if (mR.has(x)) { bad = true; break; }
            if (!mU.has(x)) ++cnt;
          }
          if (bad || cnt > k) continue;
          for (int u : U)
            if (std::binary_search(cone.begin(), cone.end(), u)) { bad = true; break; }
          if (bad) continue;
          for (int n : cone)
            if (mT.has(n)) { bad = true; break; }
          if (bad) continue;
          Rn.clear();
          std::set_union(R.begin(), R.end(), cone.begin(), cone.end(),
                         std::back_inserter(Rn));
          if (last && !VreqOk(Rn)) continue;
          Rn.push_back(-1);
          Rn.insert(Rn.end(), D.begin(), D.end());
          if (seenState.insert(Rn)) work.push_back(Rn);
        }
      }
    }
  }

  // --------------------------- combination -------------------------------
  // Disconnected KL regions are unions of pairwise disjoint, non-adjacent
  // blocks. Blocks are ranked by size (descending); combinations are built
  // in increasing rank with branch and bound on the total size.
  IntVec order;                       // rank -> block
  std::vector<IntVec> byLeafCnt;      // |U| -> ranks (ascending)
  std::vector<std::vector<IntVec>> byLeaf;  // leaf -> |U| -> ranks (ascending)
  IntVec rankSize, rankVreq;          // per rank: |R|, |Vreq|
  std::vector<uint64_t> rankSig;      // per rank: leaf signature
  std::vector<unsigned> rankStamp;
  unsigned rankStampCur = 0;
  std::vector<int> chosen;
  int best = 0;
  std::vector<std::vector<int>> bestSets;

  static bool Disjoint(const IntVec& a, const IntVec& b) {
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
      if (a[i] < b[j]) ++i;
      else if (b[j] < a[i]) ++j;
      else return false;
    }
    return true;
  }

  bool Compatible(const Block& a, const Block& b) {
    return Disjoint(a.R, b.R) && Disjoint(a.R, b.U) && Disjoint(b.R, a.U);
  }

  int SizeOfRank(int r) const { return rankSize[r]; }

  // returns false if the bound says no later rank can help
  bool TryRank(int r, int curSize, int vreqUsed, const IntVec& unionU) {
    const Block& b = blocks[order[r]];
    int sz = (int)b.R.size();
    int remaining = l - vreqUsed;
    if (curSize + remaining * sz < best) return false;
    if ((int)b.Vreq.size() > remaining) return true;
    IntVec newU;
    std::set_union(unionU.begin(), unionU.end(), b.U.begin(), b.U.end(),
                   std::back_inserter(newU));
    if ((int)newU.size() > k) return true;
    for (int c : chosen)
      if (!Compatible(blocks[order[c]], b)) return true;
    if (!chosen.empty() && !PathCond(newU)) return true;
    chosen.push_back(r);
    int ns = curSize + sz;
    if (ns > best) { best = ns; bestSets.clear(); }
    if (ns == best) bestSets.push_back(chosen);
    Rec(r, ns, vreqUsed + (int)b.Vreq.size(), newU);
    chosen.pop_back();
    return true;
  }

  void Rec(int lastRank, int curSize, int vreqUsed, const IntVec& unionU) {
    if (vreqUsed >= l) return;
    int room = k - (int)unionU.size();
    // (a) blocks that fit into the remaining leaf budget on their own
    for (int c = 0; c <= room && c < (int)byLeafCnt.size(); ++c) {
      const IntVec& lst = byLeafCnt[c];
      for (auto it = std::upper_bound(lst.begin(), lst.end(), lastRank);
           it != lst.end(); ++it)
        if (!TryRank(*it, curSize, vreqUsed, unionU)) break;
    }
    // (b) larger blocks must share a leaf with the current union. The
    // candidates are collected (without duplicates) before recursing: the
    // recursive calls reuse rankStamp, so it cannot guard this loop itself.
    if (unionU.empty()) return;
    const int remaining = l - vreqUsed;
    uint64_t sigU = 0;
    for (int x : unionU) sigU |= SigBit(x);
    unsigned stamp = ++rankStampCur;
    IntVec cand;
    for (int x : unionU) {
      for (int sU = room + 1; sU <= k; ++sU) {
        const IntVec& lst = byLeaf[x][sU];
        for (auto it = std::upper_bound(lst.begin(), lst.end(), lastRank);
             it != lst.end(); ++it) {
          int r = *it;
          // lists are sorted by rank, i.e. by decreasing size
          if (curSize + remaining * rankSize[r] < best) break;
          if (rankVreq[r] > remaining) continue;
          // necessary: |unionU u U(r)| <= k (signature lower bound)
          if (__builtin_popcountll(rankSig[r] & ~sigU) > room) continue;
          if (rankStamp[r] == stamp) continue;
          rankStamp[r] = stamp;
          cand.push_back(r);
        }
      }
    }
    // ascending rank = descending block size, so the bound allows a break
    std::sort(cand.begin(), cand.end());
    for (int r : cand)
      if (!TryRank(r, curSize, vreqUsed, unionU)) break;
  }

  void Combine(std::vector<Block>& result) {
    result.clear();
    if (blocks.empty()) return;
    order.resize(blocks.size());
    for (size_t i = 0; i < blocks.size(); ++i) order[i] = (int)i;
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
      return blocks[a].R.size() > blocks[b].R.size();
    });
    byLeafCnt.assign(k + 1, IntVec());
    byLeaf.assign(net.N, std::vector<IntVec>(k + 1));
    rankSize.assign(order.size(), 0);
    rankVreq.assign(order.size(), 0);
    rankSig.assign(order.size(), 0);
    for (int r = 0; r < (int)order.size(); ++r) {
      const Block& b = blocks[order[r]];
      rankSize[r] = (int)b.R.size();
      rankVreq[r] = (int)b.Vreq.size();
      for (int x : b.U) rankSig[r] |= SigBit(x);
      byLeafCnt[b.U.size()].push_back(r);
      for (int x : b.U) byLeaf[x][b.U.size()].push_back(r);
    }
    rankStamp.assign(order.size(), 0);
    best = SizeOfRank(0);
    Rec(-1, 0, 0, IntVec());
    for (const auto& set : bestSets) {
      Block out;
      for (int r : set) {
        const Block& b = blocks[order[r]];
        out.R.insert(out.R.end(), b.R.begin(), b.R.end());
        out.U.insert(out.U.end(), b.U.begin(), b.U.end());
        out.Vreq.insert(out.Vreq.end(), b.Vreq.begin(), b.Vreq.end());
      }
      std::sort(out.R.begin(), out.R.end());
      std::sort(out.U.begin(), out.U.end());
      out.U.erase(std::unique(out.U.begin(), out.U.end()), out.U.end());
      std::sort(out.Vreq.begin(), out.Vreq.end());
      result.push_back(std::move(out));
    }
  }
};

// Thin RAII wrapper around ABC's bsat solver.
class Sat {
 public:
  Sat() : b(sat_solver_new()) {}
  ~Sat() { sat_solver_delete(b); }
  void setNVars(int nv) { sat_solver_setnvars(b, nv); }
  int addVar() { return sat_solver_addvar(b); }
  void addClause(lit* beg, lit* end) { sat_solver_addclause(b, beg, end); }
  int solve(lit* beg, lit* end) { return sat_solver_solve(b, beg, end, 0, 0, 0, 0); }
  int value(int v) { return sat_solver_var_value(b, v); }

 private:
  sat_solver* b;
  Sat(const Sat&) = delete;
  Sat& operator=(const Sat&) = delete;
};

// ---------------------------------------------------------------------------
// Flexibility
//
// For a region (fixed leaves U) the original network is simulated bit-
// parallel: exhaustively when the PI support of the leaves and of the POs
// reachable from the region is small (the result is then exact), otherwise
// on random patterns, plus a batched SAT check for leaf values that random
// simulation never produced. For every root set V the TFO of V is
// re-simulated with the roots forced to each value c, which marks the (u, c)
// pairs that some pattern proves disallowed. What simulation cannot decide
// goes to SAT, one query at a time for *all* remaining pairs: a SAT answer is
// a counterexample that is added to the patterns (with random neighbours),
// an UNSAT answer proves all remaining pairs allowed at once.
// ---------------------------------------------------------------------------
class FlexSolver {
 public:
  explicit FlexSolver(const Net& net) : net(net) {
    mTfoR.init(net.N);
    mTfoV.init(net.N);
    mNeed.init(net.N);
    mNeedV.init(net.N);
    mObs.init(net.N);
    mInV.init(net.N);
    loc.assign(net.N, -1);
    topoIdx.assign(net.N, -1);
    for (size_t i = 0; i < net.topo.size(); ++i) topoIdx[net.topo[i]] = (int)i;
    varC.assign(net.N, -1);
    varP.assign(net.N, -1);
  }

  void BeginRegion(const IntVec& R, const IntVec& Uin) {
    U = Uin;
    n = (int)U.size();
    nu = 1 << n;
    IntVec stack;
    // TFO of the region and the POs it can reach
    mTfoR.next();
    for (int r : R) { mTfoR.set(r); stack.push_back(r); }
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      for (int fo : net.fanouts[x])
        if (!mTfoR.has(fo)) { mTfoR.set(fo); stack.push_back(fo); }
    }
    driversR.clear();
    for (int d : net.poDrivers)
      if (mTfoR.has(d)) driversR.push_back(d);
    std::sort(driversR.begin(), driversR.end());
    driversR.erase(std::unique(driversR.begin(), driversR.end()), driversR.end());
    // needed = TFI(drivers u U u R), in topological order (CIs/const first)
    mNeed.next();
    needed.clear();
    auto push = [&](int x) {
      if (!mNeed.has(x)) { mNeed.set(x); stack.push_back(x); }
    };
    for (int d : driversR) push(d);
    for (int u : U) push(u);
    for (int r : R) push(r);
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      needed.push_back(x);
      if (net.isAnd[x]) { push(net.f0[x]); push(net.f1[x]); }
    }
    std::sort(needed.begin(), needed.end(), [&](int a, int b) {
      int ka = net.isAnd[a] ? topoIdx[a] + 1 : 0, kb = net.isAnd[b] ? topoIdx[b] + 1 : 0;
      return ka != kb ? ka < kb : a < b;
    });
    int nN = (int)needed.size();
    lf0.assign(nN, -1); lf1.assign(nN, -1); lm0.assign(nN, 0); lm1.assign(nN, 0);
    for (int i = 0; i < nN; ++i) loc[needed[i]] = i;
    support.clear();
    for (int i = 0; i < nN; ++i) {
      int x = needed[i];
      if (net.isCi[x]) support.push_back(x);
      if (!net.isAnd[x]) continue;
      lf0[i] = loc[net.f0[x]]; lm0[i] = net.c0[x] ? ~0ULL : 0ULL;
      lf1[i] = loc[net.f1[x]]; lm1[i] = net.c1[x] ? ~0ULL : 0ULL;
    }
    // PIs in the TFI of the leaves
    {
      IntVec tfiU;
      CollectTfi(U, tfiU);
      leafSupport.clear();
      for (int x : tfiU)
        if (net.isCi[x]) leafSupport.push_back(x);
    }
    tmp.assign(nN, 0);
    sim.clear();
    um.clear();
    produced.assign(nu, 0);
    int nS = (int)support.size();
    exhaustive = nS <= kExhaustiveLimit;
    if (exhaustive) {
      static const uint64_t E[6] = {0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL,
                                    0xF0F0F0F0F0F0F0F0ULL, 0xFF00FF00FF00FF00ULL,
                                    0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
      int W = nS <= 6 ? 1 : 1 << (nS - 6);
      for (int w = 0; w < W; ++w) {
        int idx = NewWord();
        for (int j = 0; j < nS; ++j)
          sim[idx][loc[support[j]]] = j < 6 ? E[j] : (((w >> (j - 6)) & 1) ? ~0ULL : 0ULL);
        SimWord(idx);
      }
    } else {
      for (int w = 0; w < kRandomWords; ++w) {
        int idx = NewWord();
        for (int p : support) sim[idx][loc[p]] = Rand();
        SimWord(idx);
      }
      ResolveProduced();
    }
  }

  // Roots of V with a path to a PO driver that avoids the other roots. The
  // forced values of the other roots never reach a PO, so the flexibility of
  // V is that of the observable roots, with the others completely free.
  void ObservableRoots(const IntVec& V, IntVec& Vobs) {
    mObs.next();
    mInV.next();
    for (int v : V) mInV.set(v);
    IntVec stack;
    for (int d : driversR)
      if (!mObs.has(d)) { mObs.set(d); stack.push_back(d); }
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      if (mInV.has(x) || !net.isAnd[x]) continue;
      int fs[2] = {net.f0[x], net.f1[x]};
      for (int f : fs)
        if (mTfoR.has(f) && !mObs.has(f)) { mObs.set(f); stack.push_back(f); }
    }
    Vobs.clear();
    for (int v : V)
      if (mObs.has(v)) Vobs.push_back(v);
  }

  // masks[u] = bit mask of allowed root values for leaf value u
  void Compute(const IntVec& V, std::vector<unsigned>& masks) {
    int m = (int)V.size(), nc = 1 << m;
    unsigned full = (nc == 32) ? 0xFFFFFFFFu : ((1u << nc) - 1u);
    masks.assign(nu, full);

    // TFO of V (inside the needed cone; nothing outside it reaches a PO
    // driver or a leaf)
    mTfoV.next();
    IntVec stack, tfoV;
    for (int v : V) { mTfoV.set(v); stack.push_back(v); }
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      for (int fo : net.fanouts[x])
        if (!mTfoV.has(fo) && mNeed.has(fo)) {
          mTfoV.set(fo);
          stack.push_back(fo);
          tfoV.push_back(fo);
        }
    }
    driversV.clear();
    for (int d : driversR)
      if (mTfoV.has(d)) driversV.push_back(d);
    if (driversV.empty()) return;  // roots unobservable: everything allowed

    std::sort(tfoV.begin(), tfoV.end(),
              [&](int a, int b) { return topoIdx[a] < topoIdx[b]; });
    tfoLoc.clear();
    bnd.clear();
    for (int x : tfoV) {
      tfoLoc.push_back(loc[x]);
      if (!mTfoV.has(net.f0[x])) bnd.push_back(loc[net.f0[x]]);
      if (!mTfoV.has(net.f1[x])) bnd.push_back(loc[net.f1[x]]);
    }
    vLoc.clear();
    for (int v : V) vLoc.push_back(loc[v]);
    dLoc.clear();
    for (int d : driversV) dLoc.push_back(loc[d]);

    dis.assign(nu, 0);
    for (int w = 0; w < (int)sim.size(); ++w) SimForced(w, m);

    // candidates: values not yet proven disallowed (the original value c0 is
    // always allowed)
    std::vector<unsigned> cand(nu, 0);
    std::vector<int> c0v(nu, 0);
    bool any = false;
    for (int u = 0; u < nu; ++u) {
      if (!produced[u]) continue;  // u never produced: everything allowed
      c0v[u] = OrigRoots(u, m);
      cand[u] = full & ~dis[u] & ~(1u << c0v[u]);
      any |= cand[u] != 0;
    }
    Sat* s = nullptr;
    if (any && !exhaustive) {
      s = BuildSat(V);
      int ustar, cstar;
      while (QueryRoots(s, V, cand, ustar, cstar)) {
        int w = AddCex(cexVals);
        SimForced(w, m);
        any = false;
        for (int u = 0; u < nu; ++u) {
          cand[u] &= ~dis[u];
          if (u == ustar) cand[u] &= ~(1u << cstar);  // guarantees progress
          any |= cand[u] != 0;
        }
        if (!any) break;
      }
    }
    for (int u = 0; u < nu; ++u)
      if (produced[u]) masks[u] = cand[u] | (1u << c0v[u]);
    if (s) {
      delete s;
      for (int x : satNodes) varC[x] = varP[x] = -1;
    }
  }

 private:
  static const int kExhaustiveLimit = 10;
  static const int kRandomWords = 8;
  const Net& net;
  Marker mTfoR, mTfoV, mNeed, mNeedV, mObs, mInV;
  IntVec topoIdx, loc;
  // region data
  IntVec U, driversR, needed, support, leafSupport;
  int n = 0, nu = 1;
  bool exhaustive = true;
  IntVec lf0, lf1;
  std::vector<uint64_t> lm0, lm1;
  std::vector<std::vector<uint64_t>> sim;  // [word][local node]
  std::vector<std::vector<uint64_t>> um;   // [word][u]: patterns with U = u
  std::vector<char> produced;
  std::vector<char> cexVals;
  uint64_t rng = 0x9E3779B97F4A7C15ULL;
  // root-set data
  IntVec driversV, tfoLoc, bnd, vLoc, dLoc;
  std::vector<uint64_t> tmp;
  std::vector<unsigned> dis;
  // SAT data
  IntVec varC, varP, satNodes;
  int varMu = -1;

  uint64_t Rand() {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
  }

  int NewWord() {
    sim.emplace_back(needed.size(), 0ULL);
    um.emplace_back(nu, 0ULL);
    return (int)sim.size() - 1;
  }

  void SimWord(int w) {
    uint64_t* s = sim[w].data();
    int nN = (int)needed.size();
    for (int i = 0; i < nN; ++i) {
      if (lf0[i] >= 0)
        s[i] = (s[lf0[i]] ^ lm0[i]) & (s[lf1[i]] ^ lm1[i]);
      else if (needed[i] == net.constId)
        s[i] = ~0ULL;
    }
    uint64_t* m = um[w].data();
    for (int u = 0; u < nu; ++u) {
      uint64_t t = ~0ULL;
      for (int j = 0; j < n; ++j) {
        uint64_t v = s[loc[U[j]]];
        t &= ((u >> (n - 1 - j)) & 1) ? v : ~v;
      }
      m[u] = t;
      if (t) produced[u] = 1;
    }
  }

  // re-simulate TFO(V) of word w with V forced to every c
  void SimForced(int w, int m) {
    const uint64_t* s = sim[w].data();
    const uint64_t* uw = um[w].data();
    uint64_t* t = tmp.data();
    for (int b : bnd) t[b] = s[b];
    for (int c = 0; c < (1 << m); ++c) {
      for (int j = 0; j < m; ++j) t[vLoc[j]] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
      for (int i : tfoLoc) t[i] = (t[lf0[i]] ^ lm0[i]) & (t[lf1[i]] ^ lm1[i]);
      uint64_t diff = 0;
      for (int d : dLoc) diff |= s[d] ^ t[d];
      if (!diff) continue;
      for (int u = 0; u < nu; ++u)
        if (uw[u] & diff) dis[u] |= 1u << c;
    }
  }

  // original root values for leaf value u (taken from any pattern with U = u)
  int OrigRoots(int u, int m) {
    for (int w = 0; w < (int)sim.size(); ++w) {
      uint64_t pm = um[w][u];
      if (!pm) continue;
      int b = __builtin_ctzll(pm);
      int c = 0;
      for (int j = 0; j < m; ++j)
        if ((sim[w][vLoc[j]] >> b) & 1) c |= 1 << (m - 1 - j);
      return c;
    }
    return 0;  // unreachable: u is produced
  }

  // Add a PI pattern (values of `support`, in order) as a new word: bit 0
  // holds the pattern itself, the other bits neighbours with one or two PIs
  // flipped (differences that are hard to observe tend to cluster).
  int AddCex(const std::vector<char>& val) {
    int w = NewWord();
    int nS = (int)support.size();
    for (int j = 0; j < nS; ++j) sim[w][loc[support[j]]] = val[j] ? ~0ULL : 0ULL;
    if (nS > 0) {
      int nL = (int)leafSupport.size();
      for (int b = 1; b < 64; ++b) {
        int flips = 1 + (b & 1);
        for (int f = 0; f < flips; ++f) {
          // mostly flip PIs that feed the leaves: this changes u while
          // tending to keep whatever made the difference observable
          int x = (nL > 0 && (Rand() % 3) != 0) ? leafSupport[Rand() % nL]
                                                 : support[Rand() % nS];
          sim[w][loc[x]] ^= 1ULL << b;
        }
      }
    }
    SimWord(w);
    return w;
  }

  void ReadCex(Sat* s) {
    cexVals.assign(support.size(), 0);
    for (size_t j = 0; j < support.size(); ++j) {
      int v = varC[support[j]];
      cexVals[j] = (v >= 0) ? (char)s->value(v) : 0;
    }
  }

  // CNF of the AND nodes in `nodes` for copy C; returns false on conflict
  static void AddAnd(Sat* s, lit z, lit a, lit b) {
    lit cl[3];
    cl[0] = Abc_LitNot(z); cl[1] = a; s->addClause(cl, cl + 2);
    cl[0] = Abc_LitNot(z); cl[1] = b; s->addClause(cl, cl + 2);
    cl[0] = z; cl[1] = Abc_LitNot(a); cl[2] = Abc_LitNot(b);
    s->addClause(cl, cl + 3);
  }

  void CollectTfi(const IntVec& roots, IntVec& out) {
    mNeedV.next();
    out.clear();
    IntVec stack;
    for (int r : roots)
      if (!mNeedV.has(r)) { mNeedV.set(r); stack.push_back(r); }
    while (!stack.empty()) {
      int x = stack.back();
      stack.pop_back();
      out.push_back(x);
      if (!net.isAnd[x]) continue;
      int fs[2] = {net.f0[x], net.f1[x]};
      for (int f : fs)
        if (!mNeedV.has(f)) { mNeedV.set(f); stack.push_back(f); }
    }
  }

  void AddCopyC(Sat* s) {
    for (int x : satNodes) {
      if (x == net.constId) {
        lit l = Abc_Var2Lit(varC[x], 0);
        s->addClause(&l, &l + 1);
      } else if (net.isAnd[x]) {
        AddAnd(s, Abc_Var2Lit(varC[x], 0), Abc_Var2Lit(varC[net.f0[x]], net.c0[x]),
               Abc_Var2Lit(varC[net.f1[x]], net.c1[x]));
      }
    }
  }

  // u values not seen in simulation: produced or not? (batched SAT)
  void ResolveProduced() {
    std::vector<int> unseen;
    for (int u = 0; u < nu; ++u)
      if (!produced[u]) unseen.push_back(u);
    if (unseen.empty()) return;
    CollectTfi(U, satNodes);
    Sat* s = new Sat();
    int nv = 0;
    for (int x : satNodes) varC[x] = nv++;
    s->setNVars(nv);
    AddCopyC(s);
    while (!unseen.empty()) {
      int act = s->addVar();
      std::vector<lit> big(1, Abc_Var2Lit(act, 1));
      for (int u : unseen) {
        int e = s->addVar();
        for (int j = 0; j < n; ++j) {
          lit cl[2] = {Abc_Var2Lit(e, 1),
                       Abc_Var2Lit(varC[U[j]], !((u >> (n - 1 - j)) & 1))};
          s->addClause(cl, cl + 2);
        }
        big.push_back(Abc_Var2Lit(e, 0));
      }
      s->addClause(big.data(), big.data() + big.size());
      lit a = Abc_Var2Lit(act, 0);
      int rr = s->solve(&a, &a + 1);
      if (rr != l_True) break;
      int uNew = 0;
      for (int j = 0; j < n; ++j)
        uNew = (uNew << 1) | s->value(varC[U[j]]);
      ReadCex(s);
      AddCex(cexVals);
      produced[uNew] = 1;
      std::vector<int> rest;
      for (int u : unseen)
        if (!produced[u]) rest.push_back(u);
      unseen.swap(rest);
    }
    delete s;
    for (int x : satNodes) varC[x] = -1;
  }

  // miter: copy C on TFI(drivers(V) u U), copy C' on TFO(V) with the roots
  // free, one XOR per affected PO, varMu -> OR(XOR)
  Sat* BuildSat(const IntVec& V) {
    IntVec roots = driversV;
    roots.insert(roots.end(), U.begin(), U.end());
    CollectTfi(roots, satNodes);
    int nv = 0;
    for (int x : satNodes) {
      varC[x] = nv++;
      if (mTfoV.has(x)) varP[x] = nv++;
    }
    varMu = nv++;
    Sat* s = new Sat();
    s->setNVars(nv + (int)driversV.size());
    AddCopyC(s);
    for (int x : satNodes) {
      if (!net.isAnd[x] || !mTfoV.has(x)) continue;
      if (std::binary_search(V.begin(), V.end(), x)) continue;  // free root
      int a = net.f0[x], b = net.f1[x];
      int va = mTfoV.has(a) ? varP[a] : varC[a];
      int vb = mTfoV.has(b) ? varP[b] : varC[b];
      AddAnd(s, Abc_Var2Lit(varP[x], 0), Abc_Var2Lit(va, net.c0[x]),
             Abc_Var2Lit(vb, net.c1[x]));
    }
    std::vector<lit> orCl(1, Abc_Var2Lit(varMu, 1));
    for (size_t i = 0; i < driversV.size(); ++i) {
      int d = driversV[i];
      lit z = Abc_Var2Lit(nv + (int)i, 0);
      lit a = Abc_Var2Lit(varC[d], 0), b = Abc_Var2Lit(varP[d], 0);
      lit cl[3];
      cl[0] = Abc_LitNot(z); cl[1] = a; cl[2] = b;
      s->addClause(cl, cl + 3);
      cl[0] = Abc_LitNot(z); cl[1] = Abc_LitNot(a); cl[2] = Abc_LitNot(b);
      s->addClause(cl, cl + 3);
      orCl.push_back(z);
    }
    s->addClause(orCl.data(), orCl.data() + orCl.size());
    return s;
  }

  // Is there a PI pattern and a pair (u, c) with c in cand[u] such that the
  // pattern produces U = u and forcing the roots to c changes a PO? On SAT,
  // the pattern is left in cexVals and the pair in (ustar, cstar).
  bool QueryRoots(Sat* s, const IntVec& V, const std::vector<unsigned>& cand,
                  int& ustar, int& cstar) {
    int m = (int)V.size();
    auto uLit = [&](int u, int j) { return Abc_Var2Lit(varC[U[j]], !((u >> (n - 1 - j)) & 1)); };
    auto pLit = [&](int c, int j) { return Abc_Var2Lit(varP[V[j]], !((c >> (m - 1 - j)) & 1)); };
    std::vector<lit> as(1, Abc_Var2Lit(varMu, 0));
    int npairs = 0, lu = -1, lc = -1;
    for (int u = 0; u < nu; ++u)
      if (cand[u]) { npairs += __builtin_popcount(cand[u]); lu = u; lc = __builtin_ctz(cand[u]); }
    if (npairs == 1) {
      for (int j = 0; j < n; ++j) as.push_back(uLit(lu, j));
      for (int j = 0; j < m; ++j) as.push_back(pLit(lc, j));
    } else {
      int act = s->addVar();
      std::vector<lit> big(1, Abc_Var2Lit(act, 1));
      for (int u = 0; u < nu; ++u)
        for (unsigned cs = cand[u]; cs; cs &= cs - 1) {
          int c = __builtin_ctz(cs);
          int e = s->addVar();
          lit cl[2] = {Abc_Var2Lit(e, 1), 0};
          for (int j = 0; j < n; ++j) { cl[1] = uLit(u, j); s->addClause(cl, cl + 2); }
          for (int j = 0; j < m; ++j) { cl[1] = pLit(c, j); s->addClause(cl, cl + 2); }
          big.push_back(Abc_Var2Lit(e, 0));
        }
      s->addClause(big.data(), big.data() + big.size());
      as.push_back(Abc_Var2Lit(act, 0));
    }
    if (s->solve(as.data(), as.data() + as.size()) != l_True) return false;
    ustar = cstar = 0;
    for (int j = 0; j < n; ++j) ustar = (ustar << 1) | s->value(varC[U[j]]);
    for (int j = 0; j < m; ++j) cstar = (cstar << 1) | s->value(varP[V[j]]);
    ReadCex(s);
    return true;
  }
};

// Masks over V from masks over its subset Vobs: the roots outside Vobs are
// unconstrained.
static void ExpandMasks(const IntVec& V, const IntVec& Vobs,
                        const std::vector<unsigned>& mo, std::vector<unsigned>& masks) {
  int m = (int)V.size(), mo_n = (int)Vobs.size();
  IntVec pos;
  for (int v : Vobs) pos.push_back((int)(std::lower_bound(V.begin(), V.end(), v) - V.begin()));
  masks.assign(mo.size(), 0);
  for (int c = 0; c < (1 << m); ++c) {
    int cp = 0;
    for (int j = 0; j < mo_n; ++j) cp = (cp << 1) | ((c >> (m - 1 - pos[j])) & 1);
    for (size_t u = 0; u < mo.size(); ++u)
      if ((mo[u] >> cp) & 1) masks[u] |= 1u << c;
  }
}

// enumerate V = Vreq u S, S subset of R \ Vreq, |V| <= l
static void ForEachRootSet(const Block& b, int l, std::vector<IntVec>& out) {
  IntVec opt;
  std::set_difference(b.R.begin(), b.R.end(), b.Vreq.begin(), b.Vreq.end(),
                      std::back_inserter(opt));
  int extra = l - (int)b.Vreq.size();
  IntVec cur;
  std::function<void(int)> rec;
  rec = [&](int start) {
    IntVec V = b.Vreq;
    V.insert(V.end(), cur.begin(), cur.end());
    std::sort(V.begin(), V.end());
    out.push_back(V);
    if ((int)cur.size() == extra) return;
    for (int i = start; i < (int)opt.size(); ++i) {
      cur.push_back(opt[i]);
      rec(i + 1);
      cur.pop_back();
    }
  };
  rec(0);
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
    goto usage;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run 'strash' first).\n");
    return 1;
  }
  if (argc - globalUtilOptind != 2) goto usage;
  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 1 || l < 1 || l > 4) {
      Abc_Print(-1, "Invalid k or l.\n");
      return 1;
    }
    Net net;
    BuildNet(pNtk, net);
    std::vector<Block> regions;
    {
      KlEnum en(net, k, l);
      en.Run(regions);
    }
    FlexSolver fs(net);
    std::vector<IntVec> rootSets;
    std::vector<unsigned> masks;
    IntVec Vobs;
    std::map<IntVec, std::vector<unsigned>> obsCache;
    std::string out;
    char buf[32];
    for (const Block& b : regions) {
      rootSets.clear();
      ForEachRootSet(b, l, rootSets);
      fs.BeginRegion(b.R, b.U);
      obsCache.clear();
      for (const IntVec& V : rootSets) {
        fs.ObservableRoots(V, Vobs);
        auto it = obsCache.find(Vobs);
        if (it == obsCache.end()) {
          std::vector<unsigned> mo;
          if (Vobs.empty()) mo.assign(1u << b.U.size(), 1u);  // nothing observable
          else fs.Compute(Vobs, mo);
          it = obsCache.emplace(Vobs, std::move(mo)).first;
        }
        ExpandMasks(V, Vobs, it->second, masks);
        for (size_t i = 0; i < V.size(); ++i) {
          snprintf(buf, sizeof(buf), i ? " %d" : "%d", V[i]);
          out += buf;
        }
        out += ':';
        for (int u : b.U) {
          snprintf(buf, sizeof(buf), " %d", u);
          out += buf;
        }
        out += ':';
        for (unsigned mk : masks) {
          snprintf(buf, sizeof(buf), " %X", mk);
          out += buf;
        }
        out += '\n';
        if (out.size() > (1u << 20)) {
          fwrite(out.data(), 1, out.size(), stdout);
          out.clear();
        }
      }
    }
    fwrite(out.data(), 1, out.size(), stdout);
    fflush(stdout);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
