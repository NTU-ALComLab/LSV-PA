// lsv_kl_flex [-svh] <k> <l>
//
// Enumerates the maximum KL cuts (U, V) of a strashed AIG (|U| <= k,
// |V| <= l) and prints the complete flexibility (Boolean relation) of each.
//
// Overview
// --------
// Step 1 (enumeration, class KlSearch).
//   * k-feasible cuts of every node are enumerated bottom-up with dominance
//     filtering.  This is lossless: for every KL cut and every root v_j, the
//     set R_j of leaves first hit from v_j is an irredundant cut of v_j
//     (if R_j strictly contained another cut C of v_j, every path below a
//     leaf x in R_j \ C would hit C, so x would violate (K3)).
//   * A "pair" is (root v, non-trivial cut C of v) together with its cone
//     Cone(v, C) = nodes visited from v when stopping at C (excluding C).
//   * A KL cut is generated as a set of pairs with distinct roots such that
//     U = union of the cuts and Cone_j and U are disjoint for all j.  The
//     latter forces C_j = R_j, hence every KL cut is generated exactly once
//     and (K2) holds by construction; the interior is the union of the cones
//     minus V, and the size is the number of distinct cone nodes.
//   * Pairs are sorted by cone volume (descending) and searched by
//     branch-and-bound in increasing pair index.  |U| <= k, U and V
//     disjoint, the canonical condition and (K3) are monotone and prune the
//     search; (K4) is checked per candidate.  Extensions are taken from
//     indices (pairs by leaf / leaf count / root / cone node), and at the
//     last level only pairs that can repair a (K4) violation are tried.
// Step 2 (flexibility, class FlexSolver).
//   * By (K2) the roots are a function f of the leaves, so f(u) is always in
//     A(u), and a query (u, c) only changes the roots Delta = c XOR f(u).
//   * Random simulation excludes most (u, c) up front.  The remaining
//     queries are grouped by Delta and answered on one incremental CNF per
//     Delta: copy C on TFI(U and the PO drivers observing Delta) and a "flip"
//     copy C' (Delta roots complemented) on the logic reachable from Delta.
//     Under the assumption U = u, C' computes exactly N[V <- c].
//   * Hard queries (CDCL budget exceeded; typically reconvergent flips that
//     cancel) are resolved by SAT sweeping on the flip miter under U = u,
//     then by ABC's fraiging prover (Fra_FraigCec), then by unlimited CDCL.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "aig/aig/aig.h"
#include "proof/fra/fra.h"
#include "sat/bsat/satSolver.h"

namespace {

constexpr int kMaxK = 10;  // hard upper bound on |U| supported by this code
constexpr int kMaxL = 6;   // 2^l root values must fit into a 64-bit mask
constexpr int kConfLimit = 100;          // CDCL budget before sweeping
constexpr int kFraigConfLimit = 100000;  // last-gasp budget inside fraiging
constexpr int kSweepConfLimit = 1000;    // per equivalence in SweepFlip
constexpr int kSweepConfLimit2 = 30000;  // ... in its second pass

// ---------------------------------------------------------------------------
// Flat view of the AIG.
// ---------------------------------------------------------------------------
struct KlNet {
  int nObjs = 0;
  int constId = -1;
  std::vector<int> topo;  // AND nodes in topological order
  std::vector<int> topoPos;  // position of an AND node in topo
  std::vector<int> pis;   // PI ids
  std::vector<char> isPi, isAnd;
  std::vector<int> fanin0, fanin1;
  std::vector<char> compl0, compl1;
  std::vector<std::vector<int>> fanouts;  // AND fanouts only
  std::vector<char> drivesPo;
  std::vector<int> level;
  std::vector<std::pair<int, int>> pos;  // (driver id, complemented)
};

void BuildNet(Abc_Ntk_t* pNtk, KlNet& net) {
  net.nObjs = Abc_NtkObjNumMax(pNtk);
  int n = net.nObjs;
  net.isPi.assign(n, 0);
  net.isAnd.assign(n, 0);
  net.fanin0.assign(n, -1);
  net.fanin1.assign(n, -1);
  net.compl0.assign(n, 0);
  net.compl1.assign(n, 0);
  net.fanouts.assign(n, {});
  net.drivesPo.assign(n, 0);
  net.level.assign(n, 0);

  Abc_Obj_t* pConst = Abc_AigConst1(pNtk);
  net.constId = pConst ? Abc_ObjId(pConst) : -1;

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) {
    net.isPi[Abc_ObjId(pObj)] = 1;
    net.pis.push_back(Abc_ObjId(pObj));
  }
  Vec_Ptr_t* vDfs = Abc_NtkDfs(pNtk, 1);  // all internal nodes, topological
  Vec_PtrForEachEntry(Abc_Obj_t*, vDfs, pObj, i) {
    int id = Abc_ObjId(pObj);
    net.isAnd[id] = 1;
    net.topo.push_back(id);
    net.fanin0[id] = Abc_ObjFaninId0(pObj);
    net.fanin1[id] = Abc_ObjFaninId1(pObj);
    net.compl0[id] = (char)Abc_ObjFaninC0(pObj);
    net.compl1[id] = (char)Abc_ObjFaninC1(pObj);
  }
  Vec_PtrFree(vDfs);
  net.topoPos.assign(n, -1);
  for (size_t t = 0; t < net.topo.size(); ++t)
    net.topoPos[net.topo[t]] = (int)t;
  for (int id : net.topo) {
    net.fanouts[net.fanin0[id]].push_back(id);
    net.fanouts[net.fanin1[id]].push_back(id);
    net.level[id] =
        1 + std::max(net.level[net.fanin0[id]], net.level[net.fanin1[id]]);
  }
  Abc_NtkForEachPo(pNtk, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    net.drivesPo[d] = 1;
    net.pos.emplace_back(d, Abc_ObjFaninC0(pObj));
  }
}

// ---------------------------------------------------------------------------
// Cut enumeration.
// ---------------------------------------------------------------------------
struct Cut {
  int n = 0;
  int ids[kMaxK];
  uint64_t sig = 0;  // Bloom signature used for fast subset rejection
};

inline uint64_t SigOf(int id) { return 1ull << (id & 63); }

// Merges two sorted cuts; returns false if the union exceeds k.
bool MergeCuts(const Cut& a, const Cut& b, int k, Cut& r) {
  int i = 0, j = 0;
  r.n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j == b.n || (i < a.n && a.ids[i] < b.ids[j])) {
      x = a.ids[i++];
    } else if (i == a.n || b.ids[j] < a.ids[i]) {
      x = b.ids[j++];
    } else {
      x = a.ids[i++];
      ++j;
    }
    if (r.n == k) return false;
    r.ids[r.n++] = x;
  }
  r.sig = a.sig | b.sig;
  return true;
}

// True iff sorted cut a is a subset of sorted cut b.
bool IsSubset(const Cut& a, const Cut& b) {
  if (a.n > b.n || (a.sig & ~b.sig)) return false;
  int j = 0;
  for (int i = 0; i < a.n; ++i) {
    while (j < b.n && b.ids[j] < a.ids[i]) ++j;
    if (j == b.n || b.ids[j] != a.ids[i]) return false;
    ++j;
  }
  return true;
}

bool SameCut(const Cut& a, const Cut& b) {
  if (a.n != b.n || a.sig != b.sig) return false;
  for (int i = 0; i < a.n; ++i)
    if (a.ids[i] != b.ids[i]) return false;
  return true;
}

// Enumerates all irredundant cuts with at most k leaves; the trivial cut
// {v} is stored last for every node.  Time O(sum_v |cuts(f0)||cuts(f1)| k
// + |cuts(v)|^2 k) per node.
void EnumerateCuts(const KlNet& net, int k,
                   std::vector<std::vector<Cut>>& cuts) {
  cuts.assign(net.nObjs, {});
  auto trivial = [](int id) {
    Cut c;
    c.n = 1;
    c.ids[0] = id;
    c.sig = SigOf(id);
    return c;
  };
  for (int id : net.pis) cuts[id].push_back(trivial(id));
  if (net.constId >= 0) cuts[net.constId].push_back(trivial(net.constId));

  std::vector<Cut> cand;
  for (int v : net.topo) {
    cand.clear();
    const auto& c0 = cuts[net.fanin0[v]];
    const auto& c1 = cuts[net.fanin1[v]];
    Cut r;
    for (const Cut& a : c0)
      for (const Cut& b : c1)
        if (MergeCuts(a, b, k, r)) cand.push_back(r);
    // Smaller cuts first so that dominators are kept before dominated ones.
    std::sort(cand.begin(), cand.end(), [](const Cut& a, const Cut& b) {
      if (a.n != b.n) return a.n < b.n;
      return std::lexicographical_compare(a.ids, a.ids + a.n, b.ids,
                                          b.ids + b.n);
    });
    auto& out = cuts[v];
    for (const Cut& c : cand) {
      bool dominated = false;
      for (const Cut& kept : out) {
        if (kept.n == c.n ? SameCut(kept, c) : IsSubset(kept, c)) {
          dominated = true;
          break;
        }
      }
      if (!dominated) out.push_back(c);
    }
    out.push_back(trivial(v));
  }
}

// ---------------------------------------------------------------------------
// KL cut search.
// ---------------------------------------------------------------------------
struct Pair {
  int root;
  int n;
  int leaves[kMaxK];
  int coneBeg, coneEnd;  // range in KlSearch::conePool
  int leakBeg, leakEnd;  // range in KlSearch::leakPool
  int vol() const { return coneEnd - coneBeg; }
};

struct KlResult {
  std::vector<int> V, U;
};

class KlSearch {
 public:
  KlSearch(const KlNet& net, int k, int l) : net_(net), k_(k), l_(l) {
    stamp_.assign(net.nObjs, 0);
    coneCnt_.assign(net.nObjs, 0);
    inU_.assign(net.nObjs, 0);
    inV_.assign(net.nObjs, 0);
  }

  // Runs the search; returns all maximum KL cuts and their size.
  std::vector<KlResult> Run(int& maxSize) {
    std::vector<std::vector<Cut>> cuts;
    EnumerateCuts(net_, k_, cuts);
    BuildPairs(cuts);
    cuts.clear();
    cuts.shrink_to_fit();

    std::stable_sort(
        pairs_.begin(), pairs_.end(),
        [](const Pair& a, const Pair& b) { return a.vol() > b.vol(); });
    BuildIndices();

    // Lower bound from single-root cuts that are fanout-free by themselves;
    // these are re-collected by the main search, so nothing is recorded here.
    best_ = 0;
    for (const Pair& p : pairs_)
      if (p.leakBeg == p.leakEnd) best_ = std::max(best_, p.vol());
    results_.clear();
    Recurse(-1, 0);
    maxSize = results_.empty() ? 0 : best_;
    return results_;
  }

  size_t NumPairs() const { return pairs_.size(); }
  long long NumTried() const { return nTried_; }

 private:
  const KlNet& net_;
  int k_, l_;
  std::vector<Pair> pairs_;
  std::vector<int> conePool_, leakPool_;
  // Candidate indices, each list sorted by ascending pair index (which is
  // descending cone volume): pairs having a given leaf, and pairs having a
  // given number of leaves.
  std::vector<std::vector<int>> byLeaf_;
  std::vector<std::vector<int>> bySize_;
  // The same restricted to leak-free pairs, plus pairs by root and by cone
  // node; used at the last search level only.
  std::vector<std::vector<int>> byLeafClean_;
  std::vector<std::vector<int>> bySizeClean_;
  std::vector<std::vector<int>> byRoot_;
  std::vector<std::vector<int>> byCone_;
  std::vector<int> pairStamp_;
  int pairStampCur_ = 0;
  long long nTried_ = 0;

  // Search state.
  std::vector<int> stamp_;
  int curStamp_ = 0;
  std::vector<int> coneCnt_;  // #selected cones containing a node
  std::vector<int> inU_;      // #selected cuts containing a node
  std::vector<char> inV_;
  std::vector<int> curU_;     // distinct leaves
  std::vector<int> sel_;      // selected pair indices
  int nDistinct_ = 0;         // |union of cones|
  int best_ = 0;
  std::vector<KlResult> results_;

  int NewStamp() { return ++curStamp_; }

  // Collects Cone(v, C) and its leaky nodes for every non-trivial cut.
  void BuildPairs(const std::vector<std::vector<Cut>>& cuts) {
    std::vector<int> stack, cone;
    for (int v : net_.topo) {
      const auto& cs = cuts[v];
      for (size_t ci = 0; ci + 1 < cs.size(); ++ci) {  // skip trivial cut
        const Cut& c = cs[ci];
        int sLeaf = NewStamp();
        for (int i = 0; i < c.n; ++i) stamp_[c.ids[i]] = sLeaf;
        int sCone = NewStamp();
        cone.clear();
        stack.assign(1, v);
        stamp_[v] = sCone;
        while (!stack.empty()) {
          int w = stack.back();
          stack.pop_back();
          cone.push_back(w);
          for (int f : {net_.fanin0[w], net_.fanin1[w]}) {
            if (stamp_[f] == sLeaf || stamp_[f] == sCone) continue;
            stamp_[f] = sCone;  // f is an AND node because C is a cut
            stack.push_back(f);
          }
        }
        Pair p;
        p.root = v;
        p.n = c.n;
        std::copy(c.ids, c.ids + c.n, p.leaves);
        // (K3) restricted to the own leaves is monotone: drop early.
        for (int i = 0; i < c.n; ++i) inU_[c.ids[i]] = 1;
        bool ok = true;
        for (int i = 0; i < c.n && ok; ++i)
          ok = HasFreePathToPi(c.ids[i], p.leaves, p.n);
        for (int i = 0; i < c.n; ++i) inU_[c.ids[i]] = 0;
        if (!ok) continue;

        p.coneBeg = (int)conePool_.size();
        conePool_.insert(conePool_.end(), cone.begin(), cone.end());
        p.coneEnd = (int)conePool_.size();
        // Re-stamp the cone (HasFreePathToPi may have changed stamps).
        int sMark = NewStamp();
        for (int w : cone) stamp_[w] = sMark;
        p.leakBeg = (int)leakPool_.size();
        for (int w : cone) {
          if (w == v) continue;
          bool leaky = net_.drivesPo[w];
          for (int f : net_.fanouts[w])
            if (stamp_[f] != sMark) leaky = true;
          if (leaky) leakPool_.push_back(w);
        }
        p.leakEnd = (int)leakPool_.size();
        pairs_.push_back(p);
      }
    }
  }

  // (K3) second half: u has a path to a PI that avoids every other leaf.
  // Leaves are the nodes with inU_ > 0; `leaves` lists them.
  bool HasFreePathToPi(int u, const int* leaves, int n) {
    if (net_.isPi[u]) return true;
    bool mayBlock = false;
    for (int i = 0; i < n; ++i)
      if (leaves[i] != u && net_.level[leaves[i]] < net_.level[u])
        mayBlock = true;
    if (!mayBlock) return true;  // no other leaf can be in TFI(u)
    int s = NewStamp();
    std::vector<int> stack(1, u);
    stamp_[u] = s;
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      for (int f : {net_.fanin0[w], net_.fanin1[w]}) {
        if (stamp_[f] == s || inU_[f] > 0) continue;
        if (net_.isPi[f]) return true;
        stamp_[f] = s;
        if (net_.isAnd[f]) stack.push_back(f);
      }
    }
    return false;
  }

  // Tries to add pair i; on success the state is updated and true returned.
  bool TryAdd(int idx) {
    const Pair& p = pairs_[idx];
    if (inV_[p.root] || inU_[p.root] > 0) return false;
    int nNew = 0;
    for (int i = 0; i < p.n; ++i) {
      int x = p.leaves[i];
      if (inV_[x]) return false;               // U and V must be empty
      if (inU_[x] == 0) {
        if (coneCnt_[x] > 0) return false;     // new leaf inside a cone
        ++nNew;
      }
    }
    if ((int)curU_.size() + nNew > k_) return false;
    for (int j = p.coneBeg; j < p.coneEnd; ++j)
      if (inU_[conePool_[j]] > 0) return false;  // cone hits a leaf

    // Commit.
    for (int i = 0; i < p.n; ++i) {
      int x = p.leaves[i];
      if (inU_[x]++ == 0) curU_.push_back(x);
    }
    for (int j = p.coneBeg; j < p.coneEnd; ++j)
      if (coneCnt_[conePool_[j]]++ == 0) ++nDistinct_;
    inV_[p.root] = 1;
    sel_.push_back(idx);

    if (nNew > 0 && sel_.size() > 1) {  // single pairs were prechecked
      for (int u : curU_) {
        if (!HasFreePathToPi(u, curU_.data(), (int)curU_.size())) {
          Undo(idx);
          return false;
        }
      }
    }
    return true;
  }

  void Undo(int idx) {
    const Pair& p = pairs_[idx];
    sel_.pop_back();
    inV_[p.root] = 0;
    for (int j = p.coneBeg; j < p.coneEnd; ++j)
      if (--coneCnt_[conePool_[j]] == 0) --nDistinct_;
    for (int i = 0; i < p.n; ++i) {
      int x = p.leaves[i];
      if (--inU_[x] == 0)
        curU_.erase(std::find(curU_.begin(), curU_.end(), x));
    }
  }

  // (K4): every interior node fans out only into interior nodes or roots.
  bool IsFanoutFree() const {
    for (int idx : sel_) {
      const Pair& p = pairs_[idx];
      for (int j = p.leakBeg; j < p.leakEnd; ++j) {
        int w = leakPool_[j];
        if (inV_[w]) continue;  // w is a root, not interior
        if (net_.drivesPo[w]) return false;
        for (int f : net_.fanouts[w])
          if (coneCnt_[f] == 0) return false;
      }
    }
    return true;
  }

  void Record() {
    if (nDistinct_ < best_) return;
    if (nDistinct_ > best_) {
      best_ = nDistinct_;
      results_.clear();
    }
    KlResult r;
    for (int idx : sel_) r.V.push_back(pairs_[idx].root);
    r.U = curU_;
    std::sort(r.V.begin(), r.V.end());
    std::sort(r.U.begin(), r.U.end());
    results_.push_back(std::move(r));
  }

  void BuildIndices() {
    byLeaf_.assign(net_.nObjs, {});
    bySize_.assign(k_ + 1, {});
    if (l_ > 1) {
      byLeafClean_.assign(net_.nObjs, {});
      bySizeClean_.assign(k_ + 1, {});
      byRoot_.assign(net_.nObjs, {});
      byCone_.assign(net_.nObjs, {});
    }
    pairStamp_.assign(pairs_.size(), 0);
    for (int i = 0; i < (int)pairs_.size(); ++i) {
      const Pair& p = pairs_[i];
      bySize_[p.n].push_back(i);
      for (int j = 0; j < p.n; ++j) byLeaf_[p.leaves[j]].push_back(i);
      if (l_ == 1) continue;
      byRoot_[p.root].push_back(i);
      for (int j = p.coneBeg; j < p.coneEnd; ++j)
        byCone_[conePool_[j]].push_back(i);
      if (p.leakBeg == p.leakEnd) {
        bySizeClean_[p.n].push_back(i);
        for (int j = 0; j < p.n; ++j) byLeafClean_[p.leaves[j]].push_back(i);
      }
    }
  }

  // Finds a (K4) violation of the current selection: an interior node w
  // that drives a PO (y = -1) or has a fanout y outside every cone.
  bool FindViolation(int& w, int& y) const {
    for (int idx : sel_) {
      const Pair& p = pairs_[idx];
      for (int j = p.leakBeg; j < p.leakEnd; ++j) {
        w = leakPool_[j];
        if (inV_[w]) continue;
        y = -1;
        if (net_.drivesPo[w]) return true;
        for (int f : net_.fanouts[w])
          if (coneCnt_[f] == 0) {
            y = f;
            return true;
          }
      }
    }
    return false;
  }

  // Last search level: the added pair q must leave a fanout-free cut.
  //  * If the selection violates (K4) at interior node w, q must make w a
  //    root or cover its outside fanout y, so q is rooted at w or y lies in
  //    Cone(q).
  //  * Otherwise q is either leak-free (found like in Recurse), or one of
  //    its leaky nodes is covered by the selection, which implies that
  //    Cone(q) intersects a selected cone.
  void LastLevel(int last) {
    const int depth = l_ - 1;
    const int stamp = ++pairStampCur_;
    auto visit = [&](const std::vector<int>& lst) {
      for (auto it = std::upper_bound(lst.begin(), lst.end(), last);
           it != lst.end(); ++it) {
        int q = *it;
        if (!Promising(q, 1)) break;
        if (pairStamp_[q] == stamp) continue;
        pairStamp_[q] = stamp;
        Expand(q, depth);
      }
    };
    int w, y;
    if (FindViolation(w, y)) {
      visit(byRoot_[w]);
      if (y >= 0) visit(byCone_[y]);
      return;
    }
    const std::vector<int> leaves = curU_;
    const std::vector<int> sel = sel_;
    for (int x : leaves) visit(byLeafClean_[x]);
    for (int n = 1; n <= k_ - (int)leaves.size(); ++n) visit(bySizeClean_[n]);
    for (int idx : sel)
      for (int j = pairs_[idx].coneBeg; j < pairs_[idx].coneEnd; ++j)
        visit(byCone_[conePool_[j]]);
  }

  // Adds pair i on top of the current selection and explores extensions.
  void Expand(int i, int depth) {
    ++nTried_;
    if (!TryAdd(i)) return;
    if (IsFanoutFree()) Record();
    if (depth + 1 < l_) Recurse(i, depth + 1);
    Undo(i);
  }

  // Upper bound of the final size if pair i is added with `rem` roots left:
  // all later pairs have volume <= vol(i).
  bool Promising(int i, int rem) const {
    return nDistinct_ + pairs_[i].vol() * rem >= best_;
  }

  // Selections are generated in increasing pair index, so every set of
  // pairs is visited exactly once.  For depth >= 1, an addable pair q
  // (index > last) either shares a leaf with U (found via byLeaf_) or adds
  // |C_q| new leaves and thus has |C_q| <= k - |U| (found via bySize_).
  void Recurse(int last, int depth) {
    int rem = l_ - depth;
    if (depth == 0) {
      for (int i = 0; i < (int)pairs_.size(); ++i) {
        if (!Promising(i, rem)) break;
        Expand(i, depth);
      }
      return;
    }
    if (depth == l_ - 1) {
      LastLevel(last);
      return;
    }
    const std::vector<int> leaves = curU_;  // stable copy for this level
    // (1) Pairs sharing at least one leaf; each pair is taken from the list
    //     of its first shared leaf (in `leaves` order) to avoid repeats.
    for (size_t t = 0; t < leaves.size(); ++t) {
      const auto& lst = byLeaf_[leaves[t]];
      for (auto it = std::upper_bound(lst.begin(), lst.end(), last);
           it != lst.end(); ++it) {
        int q = *it;
        if (!Promising(q, rem)) break;
        const Pair& p = pairs_[q];
        bool earlier = false;
        for (int j = 0; j < p.n && !earlier; ++j)
          for (size_t s = 0; s < t && !earlier; ++s)
            earlier = p.leaves[j] == leaves[s];
        if (!earlier) Expand(q, depth);
      }
    }
    // (2) Leaf-disjoint pairs.
    int room = k_ - (int)leaves.size();
    for (int n = 1; n <= room; ++n) {
      const auto& lst = bySize_[n];
      for (auto it = std::upper_bound(lst.begin(), lst.end(), last);
           it != lst.end(); ++it) {
        int q = *it;
        if (!Promising(q, rem)) break;
        const Pair& p = pairs_[q];
        bool shares = false;
        for (int j = 0; j < p.n && !shares; ++j) shares = inU_[p.leaves[j]] > 0;
        if (!shares) Expand(q, depth);
      }
    }
  }
};

// ---------------------------------------------------------------------------
// Flexibility computation.
// ---------------------------------------------------------------------------
class FlexSolver {
 public:
  FlexSolver(const KlNet& net) : net_(net) {
    int n = net.nObjs;
    rootIdx_.assign(n, -1);
    inT_.assign(n, 0);
    inC_.assign(n, 0);
    simC_.assign(n, 0);
    simP_.assign(n, 0);
    varC_.assign(n, -1);
    varP_.assign(n, -1);
    inD_.assign(n, 0);
    inS_.assign(n, 0);
    local_.assign(n, 0);
    aigA_.assign(n, nullptr);
    aigB_.assign(n, nullptr);
    cand_.assign(n, 0);
    diff_.assign(n, 0);
  }

  bool fUseSim_ = true;      // random simulation and model replay
  int fVerbose_ = 0;         // 1: slow SAT queries, 2: per-cut progress
  int confLimit_ = kConfLimit;  // CDCL budget before sweeping
  int sweepLimit_ = kSweepConfLimit;    // sweeping budgets (passes 1, 2)
  int sweepLimit2_ = kSweepConfLimit2;
  long long nHardQueries_ = 0;  // queries that needed sweeping
  long long nSatCalls_ = 0;  // statistics: forcing queries sent to SAT
  long long nSatUnsat_ = 0;  // ... of which were UNSAT (c in A(u))

  // Returns the 2^|U| masks A(u); bit c of mask u is set iff c in A(u).
  std::vector<uint64_t> Compute(const std::vector<int>& V,
                                const std::vector<int>& U) {
    V_ = V;
    U_ = U;
    int n = (int)U.size(), m = (int)V.size();
    nU_ = 1 << n;
    nC_ = 1 << m;
    full_ = nC_ == 64 ? ~0ull : ((1ull << nC_) - 1);
    abctime tCut = Abc_Clock();
    Prepare();
    std::vector<uint64_t> masks(nU_, full_);
    if (drivers_.empty()) {  // no PO can observe the roots
      Cleanup();
      return masks;
    }
    produced_.assign(nU_, 0);
    excluded_.assign(nU_, 0);

    // Random simulation.
    uint64_t seed = 0x9E3779B97F4A7C15ull;
    auto rnd = [&seed]() {
      seed ^= seed << 13;
      seed ^= seed >> 7;
      seed ^= seed << 17;
      return seed;
    };
    // f(u): see below.  Simulation stops early once every u has been seen
    // and every c != f(u) has been refuted, since nothing is left to learn.
    std::vector<int> fOfU = LocalFunction();
    auto allDecided = [&]() {
      for (int u = 0; u < nU_; ++u)
        if (!produced_[u] || (excluded_[u] | (1ull << fOfU[u])) != full_)
          return false;
      return true;
    };
    const int kRounds = fUseSim_ ? 32 : 0;
    for (int r = 0; r < kRounds; ++r) {
      for (int pi : pisC_) simC_[pi] = rnd();
      Simulate();
      if (r % 4 == 3 && allDecided()) break;
    }

    // By (K2) the roots are a function f of the leaves.  For x with
    // U(x) = u we have V(x) = f(u), hence
    //   Z(x) = Z_{V<-f(u)}(x)  and  c in A(u)  iff  no x with U(x) = u has
    //   Z_{V<-c}(x) != Z_{V<-f(u)}(x).
    // In particular f(u) in A(u), and only the roots in
    //   Delta = { j | c_j != f_j(u) }  (as a bit mask: c XOR f(u))
    // are really changed.  Queries are therefore grouped by Delta; the
    // solver for Delta duplicates only the logic reachable from the roots in
    // Delta (other roots keep their value and block propagation).
    if (fVerbose_ > 1) {
      int nSeen = 0;
      for (int u = 0; u < nU_; ++u) nSeen += produced_[u];
      fprintf(stderr,
              "[lsv_kl_flex] cut: |V|=%d |U|=%d observing POs=%zu "
              "|copy C|=%zu |copy C'|=%zu, u seen by simulation=%d/%d\n",
              m, n, drivers_.size(), orderC_.size(), orderP_.size(), nSeen,
              nU_);
    }
    std::vector<char> sdc(nU_, 0);  // u is never produced
    std::vector<int> lits;

    // Q1: which leaf values not seen in simulation are produced at all?
    bool anyUnseen = false;
    for (int u = 0; u < nU_; ++u) anyUnseen |= !produced_[u];
    if (anyUnseen) {
      BuildSolver(0);
      for (int u = 0; u < nU_; ++u) {
        if (produced_[u]) continue;
        LeafLits(u, lits);
        abctime tq = Abc_Clock();
        int st = sat_solver_solve(sat_, lits.data(), lits.data() + lits.size(),
                                  0, 0, 0, 0);
        if (fVerbose_ && Abc_Clock() - tq > CLOCKS_PER_SEC / 10)
          fprintf(stderr,
                  "[lsv_kl_flex]   slow producibility query: u=%d %s %.2fs "
                  "|C|=%zu\n",
                  u, st == l_True ? "SAT" : "UNSAT",
                  1.0 * (Abc_Clock() - tq) / CLOCKS_PER_SEC,
                  solvMarked_.size());
        if (st == l_False)
          sdc[u] = 1;  // satisfiability don't care: every c allowed
        else if (fUseSim_)
          ReplayModel();
      }
      FreeSolver();
    }

    // Q2, grouped by Delta.
    std::vector<int> pending;
    for (int dm = 1; dm < nC_; ++dm) {
      pending.clear();
      for (int u = 0; u < nU_; ++u)
        if (!sdc[u] && !((excluded_[u] >> (fOfU[u] ^ dm)) & 1))
          pending.push_back(u);
      if (pending.empty()) continue;
      abctime tBuild = Abc_Clock();
      if (!BuildSolver(dm)) continue;  // Delta unobservable: all allowed
      bool fProved = SweepFlip(-1, nullptr) == kSweepUnsat;
      if (fVerbose_ > 1)
        fprintf(stderr,
                "[lsv_kl_flex]   Delta=%d: %zu queries, |C|=%zu |C'|=%zu "
                "observing POs=%zu, flip %s by sweeping, %.2fs\n",
                dm, pending.size(), solvMarked_.size(), solvD_.size(),
                obsDrivers_.size(), fProved ? "unobservable" : "not proved",
                1.0 * (Abc_Clock() - tBuild) / CLOCKS_PER_SEC);
      if (fProved) {  // every pending c is allowed
        nSatUnsat_ += (long long)pending.size();
        FreeSolver();
        continue;
      }
      for (int u : pending) {
        int c = fOfU[u] ^ dm;
        if ((excluded_[u] >> c) & 1) continue;  // refuted by a replay
        // Under U = u the flip miter forces exactly V <- c.
        LeafLits(u, lits);
        lits.push_back(Abc_Var2Lit(muVar_, 0));
        abctime tq = Abc_Clock();
        // Plain CDCL first with a conflict budget.  Miters whose two copies
        // only become equal after reconvergence (e.g. two cancelling flips)
        // are hard for CDCL alone: they go to SAT sweeping under U = u, then
        // to ABC's fraiging prover, and finally to unlimited CDCL.
        int st = sat_solver_solve(sat_, lits.data(), lits.data() + lits.size(),
                                  confLimit_, 0, 0, 0);
        bool fModel = st == l_True;  // model available in sat_
        if (st == l_Undef) {
          ++nHardQueries_;
          int act = -1;
          SweepResult sr = SweepFlip(u, &act);
          if (sr == kSweepUnsat) {
            st = l_False;
          } else if (sr == kSweepSat) {
            st = l_True;
          } else {
            LeafLits(u, lits);
            lits.push_back(act);
            lits.push_back(Abc_Var2Lit(muVar_, 0));
            st = sat_solver_solve(sat_, lits.data(), lits.data() + lits.size(),
                                  10 * confLimit_, 0, 0, 0);
            fModel = st == l_True;
            if (st == l_Undef) st = SolveByFraiging(u, c);
            if (st == l_Undef) {  // last resort: unlimited CDCL
              st = sat_solver_solve(sat_, lits.data(),
                                    lits.data() + lits.size(), 0, 0, 0, 0);
              fModel = st == l_True;
            }
          }
        }
        ++nSatCalls_;
        if (fVerbose_ && Abc_Clock() - tq > CLOCKS_PER_SEC / 10)
          fprintf(stderr,
                  "[lsv_kl_flex]   slow query: Delta=%d u=%d %s %.2fs "
                  "|C|=%zu |C'|=%zu observing POs=%zu\n",
                  dm, u, st == l_True ? "SAT" : "UNSAT",
                  1.0 * (Abc_Clock() - tq) / CLOCKS_PER_SEC,
                  solvMarked_.size(), solvD_.size(), obsDrivers_.size());
        if (st == l_True) {
          excluded_[u] |= 1ull << c;
          if (fUseSim_ && fModel) ReplayModel();
        } else {
          ++nSatUnsat_;
        }
      }
      FreeSolver();
    }
    for (int u = 0; u < nU_; ++u) masks[u] = full_ & ~excluded_[u];
    if (fVerbose_ > 1)
      fprintf(stderr, "[lsv_kl_flex]   cut done in %.2fs\n",
              1.0 * (Abc_Clock() - tCut) / CLOCKS_PER_SEC);
    Cleanup();
    return masks;
  }

 private:
  const KlNet& net_;
  std::vector<int> V_, U_;
  int nU_ = 0, nC_ = 0;
  uint64_t full_ = 0;
  std::vector<int> rootIdx_;
  std::vector<char> inT_, inC_;
  std::vector<int> listT_, listC_;  // nodes marked in inT_ / inC_
  std::vector<int> drivers_;   // distinct PO drivers in TFO(V)
  std::vector<int> pisC_;      // PIs in TFI(U + D)
  std::vector<int> orderC_;    // AND nodes of copy C, topological
  std::vector<int> orderP_;    // AND nodes of copy C' (in T, not roots)
  bool useConst_ = false;
  std::vector<uint64_t> simC_, simP_;
  std::vector<char> produced_;
  std::vector<uint64_t> excluded_;
  // Per-solver state (see BuildSolver).
  std::vector<int> varC_, varP_;
  std::vector<char> inDelta_;    // root index j is in Delta
  std::vector<char> cand_, diff_;  // sweeping: candidate / still differs
  std::vector<char> inD_, inS_;  // node in copy C' / in copy C of the solver
  std::vector<int> solvD_, solvMarked_, obsDrivers_;
  std::vector<char> local_;      // scratch values/marks for LocalFunction
  std::vector<Aig_Obj_t*> aigA_, aigB_;  // node maps for SolveByFraiging
  int muVar_ = -1;
  sat_solver* sat_ = nullptr;

  // Collects T = TFO(V), the observing PO drivers D and copy C = TFI(U + D)
  // in time O(|T| + |TFI(U + D)| log) instead of O(|N|) per cut.
  void Prepare() {
    inDelta_.assign(V_.size(), 0);
    listT_.clear();
    for (size_t j = 0; j < V_.size(); ++j) {
      rootIdx_[V_[j]] = (int)j;
      inT_[V_[j]] = 1;
      listT_.push_back(V_[j]);
    }
    for (size_t i = 0; i < listT_.size(); ++i)  // BFS over fanouts
      for (int f : net_.fanouts[listT_[i]])
        if (!inT_[f]) {
          inT_[f] = 1;
          listT_.push_back(f);
        }
    drivers_.clear();
    for (const auto& po : net_.pos)
      if (inT_[po.first] &&
          std::find(drivers_.begin(), drivers_.end(), po.first) ==
              drivers_.end())
        drivers_.push_back(po.first);
    // Copy C: TFI(U + D).
    listC_.clear();
    std::vector<int> stack(U_.begin(), U_.end());
    stack.insert(stack.end(), drivers_.begin(), drivers_.end());
    for (int x : stack)
      if (!inC_[x]) {
        inC_[x] = 1;
        listC_.push_back(x);
      }
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      if (!net_.isAnd[w]) continue;
      for (int f : {net_.fanin0[w], net_.fanin1[w]})
        if (!inC_[f]) {
          inC_[f] = 1;
          listC_.push_back(f);
          stack.push_back(f);
        }
    }
    pisC_.clear();
    orderC_.clear();
    for (int x : listC_) {
      if (net_.isPi[x]) pisC_.push_back(x);
      if (net_.isAnd[x]) orderC_.push_back(x);
    }
    std::sort(pisC_.begin(), pisC_.end());
    std::sort(orderC_.begin(), orderC_.end(), [this](int a, int b) {
      return net_.topoPos[a] < net_.topoPos[b];
    });
    useConst_ = net_.constId >= 0 && inC_[net_.constId];
    orderP_.clear();
    for (int w : orderC_)
      if (inT_[w] && rootIdx_[w] < 0) orderP_.push_back(w);
  }

  // Returns f(u) (as a root-value index) for every leaf value u by
  // evaluating the cut's cone from the leaves.  Time O(2^n |cone|).
  std::vector<int> LocalFunction() {
    // Collect the cone between V and U, then order it topologically.
    std::vector<int> cone, stack(V_.begin(), V_.end());
    for (int u : U_) local_[u] = 2;  // 2 = leaf marker
    for (int v : V_) local_[v] = 3;  // 3 = visited
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      cone.push_back(w);
      for (int f : {net_.fanin0[w], net_.fanin1[w]})
        if (local_[f] == 0) {
          local_[f] = 3;
          stack.push_back(f);
        }
    }
    std::sort(cone.begin(), cone.end(), [this](int a, int b) {
      return net_.topoPos[a] < net_.topoPos[b];
    });
    int n = (int)U_.size(), m = (int)V_.size();
    std::vector<int> res(nU_, 0);
    for (int u = 0; u < nU_; ++u) {
      for (int j = 0; j < n; ++j) local_[U_[j]] = (u >> (n - 1 - j)) & 1;
      for (int w : cone)
        local_[w] = (local_[net_.fanin0[w]] ^ net_.compl0[w]) &
                    (local_[net_.fanin1[w]] ^ net_.compl1[w]);
      int c = 0;
      for (int j = 0; j < m; ++j) c = (c << 1) | local_[V_[j]];
      res[u] = c;
    }
    for (int w : cone) local_[w] = 0;
    for (int u : U_) local_[u] = 0;
    return res;
  }

  void Cleanup() {
    for (int v : V_) rootIdx_[v] = -1;
    for (int w : listT_) inT_[w] = 0;
    for (int w : listC_) inC_[w] = 0;
  }

  // Value of node x in copy C' for root assignment c (bit-parallel).
  uint64_t ValP(int x, int c) const {
    int j = rootIdx_[x];
    if (j >= 0) {
      int m = (int)V_.size();
      return ((c >> (m - 1 - j)) & 1) ? ~0ull : 0ull;
    }
    return inT_[x] ? simP_[x] : simC_[x];
  }

  // Simulates 64 patterns given in simC_ of pisC_; updates produced_ and
  // excluded_.  Time O(|orderC| + 2^m (|orderP| + |D|) + 64 n).
  void Simulate() {
    if (useConst_) simC_[net_.constId] = ~0ull;
    for (int w : orderC_) {
      uint64_t a = simC_[net_.fanin0[w]] ^ (net_.compl0[w] ? ~0ull : 0ull);
      uint64_t b = simC_[net_.fanin1[w]] ^ (net_.compl1[w] ? ~0ull : 0ull);
      simC_[w] = a & b;
    }
    int n = (int)U_.size();
    int uIdx[64];
    for (int b = 0; b < 64; ++b) {
      int idx = 0;
      for (int j = 0; j < n; ++j)
        idx = (idx << 1) | (int)((simC_[U_[j]] >> b) & 1);
      uIdx[b] = idx;
      produced_[idx] = 1;
    }
    for (int c = 0; c < nC_; ++c) {
      for (int w : orderP_) {
        uint64_t a = ValP(net_.fanin0[w], c) ^ (net_.compl0[w] ? ~0ull : 0ull);
        uint64_t b = ValP(net_.fanin1[w], c) ^ (net_.compl1[w] ? ~0ull : 0ull);
        simP_[w] = a & b;
      }
      uint64_t diff = 0;
      for (int d : drivers_) diff |= ValP(d, c) ^ simC_[d];
      while (diff) {
        int b = __builtin_ctzll(diff);
        excluded_[uIdx[b]] |= 1ull << c;
        diff &= diff - 1;
      }
    }
  }

  // Replays the current SAT model as a (replicated) simulation pattern.
  // PIs outside the solver's cone do not influence U or the observing
  // drivers, so any value (0) preserves the witness.
  void ReplayModel() {
    for (int pi : pisC_)
      simC_[pi] = (varC_[pi] >= 0 && sat_solver_var_value(sat_, varC_[pi]))
                      ? ~0ull
                      : 0ull;
    Simulate();
  }

  void LeafLits(int u, std::vector<int>& lits) const {
    int n = (int)U_.size();
    lits.clear();
    for (int j = 0; j < n; ++j)
      lits.push_back(Abc_Var2Lit(varC_[U_[j]], !((u >> (n - 1 - j)) & 1)));
  }

  // True iff x is a root whose value is changed (j in Delta).
  bool IsDeltaRoot(int x) const {
    return rootIdx_[x] >= 0 && inDelta_[rootIdx_[x]];
  }

  int LitC(int x, int fCompl) const { return Abc_Var2Lit(varC_[x], fCompl); }
  // Literal of x in the flip copy C'.  Delta roots are complemented and the
  // other roots keep their value.  Under U = u the roots of copy C equal
  // f(u), so C' then computes exactly N[V <- f(u) XOR Delta].
  int LitP(int x, int fCompl) const {
    if (IsDeltaRoot(x)) return Abc_Var2Lit(varC_[x], !fCompl);
    return Abc_Var2Lit(inD_[x] ? varP_[x] : varC_[x], fCompl);
  }

  void AddAnd(int y, int a, int b) {
    int c1[2] = {Abc_LitNot(y), a};
    int c2[2] = {Abc_LitNot(y), b};
    int c3[3] = {y, Abc_LitNot(a), Abc_LitNot(b)};
    sat_solver_addclause(sat_, c1, c1 + 2);
    sat_solver_addclause(sat_, c2, c2 + 2);
    sat_solver_addclause(sat_, c3, c3 + 3);
  }

  // Builds the CNF for the roots in dm (a root-value bit mask); dm = 0
  // builds copy C on TFI(U) only (for the producibility question).
  // Copy C' consists of D = nodes reachable from the Delta roots without
  // passing another root; copy C covers TFI(U + observing drivers).
  // Returns false (and builds nothing) if no PO observes the Delta roots.
  // Time and size O(|TFI(U + D)| + |D|).
  bool BuildSolver(int dm) {
    int m = (int)V_.size();
    inDelta_.assign(m, 0);
    for (int j = 0; j < m; ++j) inDelta_[j] = (dm >> (m - 1 - j)) & 1;
    solvD_.clear();
    obsDrivers_.clear();
    if (dm) {
      for (int w : orderP_) {
        int f0 = net_.fanin0[w], f1 = net_.fanin1[w];
        if (IsDeltaRoot(f0) || inD_[f0] || IsDeltaRoot(f1) || inD_[f1]) {
          inD_[w] = 1;
          solvD_.push_back(w);
        }
      }
      for (int d : drivers_)
        if (IsDeltaRoot(d) || inD_[d]) obsDrivers_.push_back(d);
      if (obsDrivers_.empty()) {
        FreeSolver();
        return false;
      }
    }
    // Copy C: TFI(U + observing drivers).
    std::vector<int> stack(U_.begin(), U_.end());
    stack.insert(stack.end(), obsDrivers_.begin(), obsDrivers_.end());
    solvMarked_.clear();
    for (int x : stack)
      if (!inS_[x]) {
        inS_[x] = 1;
        solvMarked_.push_back(x);
      }
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      if (!net_.isAnd[w]) continue;
      for (int f : {net_.fanin0[w], net_.fanin1[w]})
        if (!inS_[f]) {
          inS_[f] = 1;
          solvMarked_.push_back(f);
          stack.push_back(f);
        }
    }
    // Nodes of D outside TFI(observing drivers + U) are irrelevant (their
    // propagation is blocked by unchanged roots); dropping them keeps every
    // remaining C' node's fanins inside the (fanin-closed) copy C.
    size_t kept = 0;
    for (int w : solvD_) {
      if (inS_[w])
        solvD_[kept++] = w;
      else
        inD_[w] = 0;
    }
    solvD_.resize(kept);

    int nVars = 0;
    for (int pi : pisC_)
      if (inS_[pi]) varC_[pi] = nVars++;
    bool useConst = net_.constId >= 0 && inS_[net_.constId];
    if (useConst) varC_[net_.constId] = nVars++;
    for (int w : orderC_)
      if (inS_[w]) varC_[w] = nVars++;
    for (int w : solvD_) varP_[w] = nVars++;
    int xorBase = nVars;
    nVars += (int)obsDrivers_.size();
    muVar_ = nVars++;

    sat_ = sat_solver_new();
    sat_solver_setnvars(sat_, nVars);
    if (useConst) {
      int lit = LitC(net_.constId, 0);
      sat_solver_addclause(sat_, &lit, &lit + 1);
    }
    for (int w : orderC_)
      if (inS_[w])
        AddAnd(LitC(w, 0), LitC(net_.fanin0[w], net_.compl0[w]),
               LitC(net_.fanin1[w], net_.compl1[w]));
    for (int w : solvD_)
      AddAnd(LitP(w, 0), LitP(net_.fanin0[w], net_.compl0[w]),
             LitP(net_.fanin1[w], net_.compl1[w]));
    // x_d -> (C(d) != C'(d)); mu -> OR_d x_d.  One-sided encoding suffices
    // because mu is only ever assumed true.
    std::vector<int> muClause{Abc_Var2Lit(muVar_, 1)};
    for (size_t i = 0; i < obsDrivers_.size(); ++i) {
      int d = obsDrivers_[i];
      int x = Abc_Var2Lit(xorBase + (int)i, 0);
      int a = LitC(d, 0), b = LitP(d, 0);
      int c1[3] = {Abc_LitNot(x), a, b};
      int c2[3] = {Abc_LitNot(x), Abc_LitNot(a), Abc_LitNot(b)};
      sat_solver_addclause(sat_, c1, c1 + 3);
      sat_solver_addclause(sat_, c2, c2 + 3);
      muClause.push_back(x);
    }
    sat_solver_addclause(sat_, muClause.data(),
                         muClause.data() + muClause.size());
    return true;
  }

  // Simulates 64 patterns of the flip miter: copy C on the solver's cone
  // (from the PI words in simC_) and copy C' on D.  Only patterns with
  // U = u count (all patterns if u < 0).  Clears cand_[w] for every D node w
  // whose two copies differ on a counted pattern.  Returns true iff some
  // observing driver differs on a counted pattern.
  bool SimulateFlip(int u) {
    if (net_.constId >= 0) simC_[net_.constId] = ~0ull;
    for (int w : orderC_)
      if (inS_[w])
        simC_[w] =
            (simC_[net_.fanin0[w]] ^ (net_.compl0[w] ? ~0ull : 0ull)) &
            (simC_[net_.fanin1[w]] ^ (net_.compl1[w] ? ~0ull : 0ull));
    uint64_t mask = ~0ull;
    if (u >= 0) {
      int n = (int)U_.size();
      for (int j = 0; j < n; ++j)
        mask &= ((u >> (n - 1 - j)) & 1) ? simC_[U_[j]] : ~simC_[U_[j]];
    }
    auto valFlip = [this](int x) {
      if (IsDeltaRoot(x)) return ~simC_[x];
      return inD_[x] ? simP_[x] : simC_[x];
    };
    for (int w : solvD_) {
      simP_[w] = (valFlip(net_.fanin0[w]) ^ (net_.compl0[w] ? ~0ull : 0ull)) &
                 (valFlip(net_.fanin1[w]) ^ (net_.compl1[w] ? ~0ull : 0ull));
      if ((simP_[w] ^ simC_[w]) & mask) cand_[w] = 0;
    }
    for (int d : obsDrivers_)
      if ((valFlip(d) ^ simC_[d]) & mask) return true;
    return false;
  }

  enum SweepResult { kSweepUnsat, kSweepSat, kSweepUnknown };

  // SAT sweeping on the flip miter of the current Delta, either globally
  // (u < 0) or under the constraint U = u.  D nodes whose two copies agree
  // on all (relevant) simulation patterns are proved equal in topological
  // order with a small conflict budget; every proved equivalence
  // C'(w) == C(w) is added to the solver, guarded by the activation literal
  // *pAct when it was proved under U = u.  Returns
  //   kSweepUnsat   no observing driver differs (the flip is unobservable
  //                 for every x, resp. for every x with U(x) = u),
  //   kSweepSat     a simulated pattern with U = u observes the flip
  //                 (u >= 0 only), or
  //   kSweepUnknown otherwise; the learned equivalences remain and make the
  //                 final query easier (assume *pAct when u >= 0).
  SweepResult SweepFlip(int u, int* pAct) {
    abctime tStart = Abc_Clock();
    int nProofs[3] = {0, 0, 0};
    for (int d : obsDrivers_)
      if (IsDeltaRoot(d)) return u < 0 ? kSweepUnknown : kSweepSat;
    std::vector<int> assump;
    int act = -1;
    if (u >= 0) {
      LeafLits(u, assump);
      act = Abc_Var2Lit(sat_solver_addvar(sat_), 0);
      assump.push_back(act);
    }
    if (pAct) *pAct = act;
    for (int w : solvD_) {
      cand_[w] = 1;
      diff_[w] = 1;
    }
    uint64_t seed = 0x2545F4914F6CDD1Dull + (uint64_t)(u + 1);
    auto rnd = [&seed]() {
      seed ^= seed << 13;
      seed ^= seed >> 7;
      seed ^= seed << 17;
      return seed;
    };
    const int kRounds = 8;
    for (int r = 0; r < kRounds; ++r) {
      for (int pi : pisC_)
        if (inS_[pi]) simC_[pi] = rnd();
      if (SimulateFlip(u)) return u < 0 ? kSweepUnknown : kSweepSat;
    }

    auto equalLits = [this, act](int a, int b) {
      int c1[3] = {Abc_LitNot(a), b, 0};
      int c2[3] = {a, Abc_LitNot(b), 0};
      int nLits = 2;
      if (act >= 0) {
        c1[2] = c2[2] = Abc_LitNot(act);
        nLits = 3;
      }
      sat_solver_addclause(sat_, c1, c1 + nLits);
      sat_solver_addclause(sat_, c2, c2 + nLits);
    };
    auto differs = [this](int x) {
      return IsDeltaRoot(x) || (inD_[x] && diff_[x]);
    };
    auto countDiffDrivers = [this]() {
      int cnt = 0;
      for (int d : obsDrivers_) cnt += inD_[d] && diff_[d];
      return cnt;
    };
    // Pass 1 tries every candidate with a small budget; pass 2 (only under
    // U = u) retries the undecided ones with a larger budget, profiting
    // from the equivalences learned meanwhile.  cand_: 1 = candidate,
    // 2 = undecided in pass 1, 0 = refuted.
    const int nPasses = u >= 0 ? 2 : 1;
    for (int pass = 0; pass < nPasses; ++pass) {
      if (pass > 0 && (nProofs[2] == 0 || countDiffDrivers() == 0)) break;
      const int budget = pass == 0 ? sweepLimit_ : sweepLimit2_;
      for (int w : solvD_) {
        if (!diff_[w]) continue;
        int a = LitC(w, 0), b = LitP(w, 0);
        if (!differs(net_.fanin0[w]) && !differs(net_.fanin1[w])) {
          equalLits(a, b);  // implied by the fanin equivalences
          diff_[w] = 0;
          continue;
        }
        if (cand_[w] != (pass == 0 ? 1 : 2)) continue;
        // Pass 2 retries only the frontier: a node whose differing fanin is
        // itself undecided is as hard as that fanin (and becomes a cheap
        // structural merge once the fanin is proved).
        if (pass > 0 &&
            ((inD_[net_.fanin0[w]] && diff_[net_.fanin0[w]] &&
              cand_[net_.fanin0[w]] == 2) ||
             (inD_[net_.fanin1[w]] && diff_[net_.fanin1[w]] &&
              cand_[net_.fanin1[w]] == 2)))
          continue;
        // x -> (a != b); UNSAT under x (and U = u) proves a == b.
        int x = Abc_Var2Lit(sat_solver_addvar(sat_), 0);
        int c1[3] = {Abc_LitNot(x), a, b};
        int c2[3] = {Abc_LitNot(x), Abc_LitNot(a), Abc_LitNot(b)};
        sat_solver_addclause(sat_, c1, c1 + 3);
        sat_solver_addclause(sat_, c2, c2 + 3);
        assump.push_back(x);
        int st = sat_solver_solve(sat_, assump.data(),
                                  assump.data() + assump.size(), budget, 0, 0,
                                  0);
        assump.pop_back();
        ++nProofs[st == l_False ? 0 : st == l_True ? 1 : 2];
        if (st == l_False) {
          equalLits(a, b);
          diff_[w] = 0;
        } else if (st == l_True) {
          cand_[w] = 0;
          // Refine the remaining candidates with the counter-example.
          for (int pi : pisC_)
            if (inS_[pi])
              simC_[pi] = sat_solver_var_value(sat_, varC_[pi]) ? ~0ull : 0ull;
          if (SimulateFlip(u)) return u < 0 ? kSweepUnknown : kSweepSat;
        } else {
          cand_[w] = 2;
        }
      }
    }
    int nDiffDrivers = countDiffDrivers();
    if (fVerbose_ > 1) {
      int nDiff = 0;
      for (int w : solvD_) nDiff += diff_[w];
      fprintf(stderr,
              "[lsv_kl_flex]     sweep u=%d: proofs eq/neq/undef=%d/%d/%d, "
              "D nodes still differing=%d/%zu, drivers differing=%d, %.2fs\n",
              u, nProofs[0], nProofs[1], nProofs[2], nDiff, solvD_.size(),
              nDiffDrivers, 1.0 * (Abc_Clock() - tStart) / CLOCKS_PER_SEC);
    }
    return nDiffDrivers ? kSweepUnknown : kSweepUnsat;
  }

  // Decides the query (u, c) of the current solver's Delta with ABC's
  // fraiging-based miter prover (Fra_FraigCec).  The miter is built as a
  // strashed AIG: copy C is the original logic of TFI(U + observing
  // drivers); copy C' reuses C's objects outside D and uses the constants
  // c_j for the Delta roots, so structural hashing shares all unaffected
  // logic.  Output: [U = u] AND OR_d (C(d) XOR C'(d)).
  // Returns l_True (SAT, replayed into the simulation), l_False or l_Undef.
  int SolveByFraiging(int u, int c) {
    int n = (int)U_.size(), m = (int)V_.size();
    Aig_Man_t* p = Aig_ManStart(1 + (int)(solvMarked_.size() + solvD_.size()));
    std::vector<int> ciPis;  // PI id of every CI, in CI order
    for (int pi : pisC_)
      if (inS_[pi]) {
        aigA_[pi] = Aig_ObjCreateCi(p);
        ciPis.push_back(pi);
      }
    if (net_.constId >= 0 && inS_[net_.constId])
      aigA_[net_.constId] = Aig_ManConst1(p);
    for (int w : orderC_)
      if (inS_[w])
        aigA_[w] = Aig_And(
            p, Aig_NotCond(aigA_[net_.fanin0[w]], net_.compl0[w]),
            Aig_NotCond(aigA_[net_.fanin1[w]], net_.compl1[w]));
    auto valB = [&](int x) -> Aig_Obj_t* {
      if (IsDeltaRoot(x))
        return Aig_NotCond(Aig_ManConst1(p),
                           !((c >> (m - 1 - rootIdx_[x])) & 1));
      return inD_[x] ? aigB_[x] : aigA_[x];
    };
    for (int w : solvD_)
      aigB_[w] = Aig_And(p, Aig_NotCond(valB(net_.fanin0[w]), net_.compl0[w]),
                         Aig_NotCond(valB(net_.fanin1[w]), net_.compl1[w]));
    Aig_Obj_t* diff = Aig_ManConst0(p);
    for (int d : obsDrivers_)
      diff = Aig_Or(p, diff, Aig_Exor(p, aigA_[d], valB(d)));
    Aig_Obj_t* cond = Aig_ManConst1(p);
    for (int j = 0; j < n; ++j)
      cond = Aig_And(p, cond,
                     Aig_NotCond(aigA_[U_[j]], !((u >> (n - 1 - j)) & 1)));
    Aig_ObjCreateCo(p, Aig_And(p, diff, cond));
    Aig_ManCleanup(p);

    int ret = Fra_FraigCec(&p, kFraigConfLimit, 0);
    int st = ret == 1 ? l_False : ret == 0 ? l_True : l_Undef;
    if (st == l_True && fUseSim_ && p->pData) {
      // Fra_FraigCec keeps the CI order; replay the counter-example.
      const int* model = (const int*)p->pData;
      for (int pi : pisC_) simC_[pi] = 0;
      for (size_t i = 0; i < ciPis.size(); ++i)
        simC_[ciPis[i]] = model[i] ? ~0ull : 0ull;
      Simulate();
    }
    Aig_ManStop(p);
    return st;
  }

  void FreeSolver() {
    if (sat_) sat_solver_delete(sat_);
    sat_ = nullptr;
    for (int w : solvD_) {
      inD_[w] = 0;
      varP_[w] = -1;
    }
    for (int x : solvMarked_) {
      inS_[x] = 0;
      varC_[x] = -1;
    }
    solvD_.clear();
    solvMarked_.clear();
    inDelta_.assign(V_.size(), 0);
  }
};

// ---------------------------------------------------------------------------
// Command.
// ---------------------------------------------------------------------------
int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  int fVerbose = 0;
  int fNoSim = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "svh")) != EOF) {
    switch (c) {
      case 's':
        ++fNoSim;
        break;
      case 'v':
        ++fVerbose;
        break;
      case 'h':
      default:
        goto usage;
    }
  }
  if (argc - globalUtilOptind != 2) goto usage;
  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 1 || k > kMaxK || l < 1 || l > kMaxL) {
      Abc_Print(-1, "k must be in [1, %d] and l in [1, %d].\n", kMaxK, kMaxL);
      return 1;
    }
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "The network is not an AIG; run \"strash\" first.\n");
      return 1;
    }
    abctime t0 = Abc_Clock();
    KlNet net;
    BuildNet(pNtk, net);
    KlSearch search(net, k, l);
    int maxSize = 0;
    std::vector<KlResult> res = search.Run(maxSize);
    abctime t1 = Abc_Clock();
    if (fVerbose)
      fprintf(stderr,
              "[lsv_kl_flex] ANDs=%zu pairs=%zu expanded=%lld max size=%d "
              "#max cuts=%zu search=%.2fs\n",
              net.topo.size(), search.NumPairs(), search.NumTried(), maxSize,
              res.size(), 1.0 * (t1 - t0) / CLOCKS_PER_SEC);
    FlexSolver flex(net);
    flex.fUseSim_ = !fNoSim;
    // Testing aids: -s takes every query to sweeping, -s -s to fraiging.
    if (fNoSim) flex.confLimit_ = 1;
    if (fNoSim > 1) flex.sweepLimit_ = flex.sweepLimit2_ = 1;
    flex.fVerbose_ = fVerbose;
    for (const KlResult& r : res) {
      std::vector<uint64_t> masks = flex.Compute(r.V, r.U);
      for (size_t i = 0; i < r.V.size(); ++i)
        printf(i ? " %d" : "%d", r.V[i]);
      printf(":");
      for (int u : r.U) printf(" %d", u);
      printf(":");
      for (uint64_t mk : masks) printf(" %llX", (unsigned long long)mk);
      printf("\n");
    }
    fflush(stdout);
    if (fVerbose)
      fprintf(stderr,
              "[lsv_kl_flex] flexibility=%.2fs SAT calls=%lld (UNSAT %lld, "
              "hard %lld)\n",
              1.0 * (Abc_Clock() - t1) / CLOCKS_PER_SEC, flex.nSatCalls_,
              flex.nSatUnsat_, flex.nHardQueries_);
    return 0;
  }

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-svh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : maximum number of leaves\n");
  Abc_Print(-2, "\t<l>   : maximum number of roots\n");
  Abc_Print(-2, "\t-s    : no simulation, every query takes the slow path "
                "(for testing)\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

}  // namespace

void Lsv_KlFlexInit(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}
