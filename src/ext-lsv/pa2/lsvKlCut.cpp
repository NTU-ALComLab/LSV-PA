#include <algorithm>
#include <cstdint>
#include <cstdio>

#include "ext-lsv/pa2/lsvKl.h"

// Step 1: enumerating the maximum KL cuts.
//
// For a KL cut (U, V) and a node w reached from V without passing a leaf, let
// F(w) be the leaves that w reaches without passing another leaf. F(w) is a
// cut of w with at most k leaves, F(w) = F(fanin0) U F(fanin1), and U is the
// union of F(v) over the roots. So we enumerate the k-feasible cuts of every
// node as in PA1, then pick one root at a time together with one of its cuts
// and keep the union of the cuts as U.
//
// Cuts that can never be some F(w) of a KL cut are dropped while enumerating:
//   - a cut with a leaf x that w cannot reach without passing another leaf;
//   - a cut C that has a smaller cut C' (C' strictly inside C): every path
//     from a leaf x in C \ C' down to a PI hits C', so x would be a redundant
//     leaf and (K3) would fail.
//
// A root may only be given the cut C = F(v) it really has in the final U (any
// other choice would build the same (U, V) once more, with a wrong cone). This
// is checked as roots are added:
//   - the cone of v down to C must not contain a leaf picked earlier, and
//   - the new leaves must not lie inside the cones picked earlier.
// Both conditions can only get worse when more roots are added, so a choice
// that breaks one of them is dropped together with everything built on it.
// With them, the cones of the roots never change, the node set of the cut
// (roots + interior) is the union of the cones, and (K2) holds because every
// cone ends at a cut.
//
// The search adds one root at a time and uses (K4) to decide which roots are
// worth trying next. Call an interior node bad if it has a fanout outside the
// cut or drives a PO. A bad node w can only be repaired by a later root that
// is w itself, or whose cone contains a fanout f of w that is outside the cut
// (such an f has to end up inside the cut). So while the partial cut has a bad
// node, the next root is one of these few "fixers" of the largest bad node.
// Only when there is no bad node may a "free" root be added, and free roots
// are added in descending ID order. Every KL cut is still found: add its
// largest root first, then fixers taken from its own roots while there is a
// bad node, then its largest remaining root, and so on. The same cut may be
// found in several orders; duplicates are removed at the end.
//
// For the last root, a free root must leave no bad node, so its cone must be
// fanout-free on its own or overlap the partial cut. Finally, a branch is cut
// off when even l maximum cones could not reach the best size found so far.

namespace {

const int kMaxLeaves = 6;

struct Cut {
  int n;
  int leaf[kMaxLeaves];  // ascending
  uint64_t sig;          // OR of 1 << (leaf % 64)
};

inline uint64_t Sig(int id) { return (uint64_t)1 << (id & 63); }

Cut Unit(int id) {
  Cut c;
  c.n = 1;
  c.leaf[0] = id;
  c.sig = Sig(id);
  return c;
}

// out = a U b, or 0 if that needs more than k leaves.
int Merge(const Cut& a, const Cut& b, int k, Cut& out) {
  if (__builtin_popcountll(a.sig | b.sig) > k) {
    return 0;
  }
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j == b.n || (i < a.n && a.leaf[i] < b.leaf[j])) {
      x = a.leaf[i++];
    } else if (i == a.n || b.leaf[j] < a.leaf[i]) {
      x = b.leaf[j++];
    } else {
      x = a.leaf[i++];
      ++j;
    }
    if (n == k) {
      return 0;
    }
    out.leaf[n++] = x;
  }
  out.n = n;
  out.sig = a.sig | b.sig;
  return 1;
}

// a is a subset of b.
int IsSubset(const Cut& a, const Cut& b) {
  if (a.n > b.n || (a.sig & ~b.sig)) {
    return 0;
  }
  int j = 0;
  for (int i = 0; i < a.n; ++i) {
    while (j < b.n && b.leaf[j] < a.leaf[i]) {
      ++j;
    }
    if (j == b.n || b.leaf[j] != a.leaf[i]) {
      return 0;
    }
    ++j;
  }
  return 1;
}

bool CutLess(const Cut& a, const Cut& b) {
  if (a.n != b.n) {
    return a.n < b.n;
  }
  return std::lexicographical_compare(a.leaf, a.leaf + a.n, b.leaf,
                                      b.leaf + b.n);
}

bool CutEqual(const Cut& a, const Cut& b) {
  return a.n == b.n && std::equal(a.leaf, a.leaf + a.n, b.leaf);
}

// One way to pick a root: root r with cut C. Its cone (in conePool_) is the
// nodes visited from r on the way down to C, r included and C excluded.
struct Choice {
  int root;
  Cut cut;
  int coneBeg, coneLen;
};

class KlSearch {
 public:
  KlSearch(Abc_Ntk_t* pNtk, int k, int l, std::vector<Lsv_KlCut_t>& result)
      : pNtk_(pNtk), k_(k), l_(l), result_(result) {}

  int Run(int fVerbose);

 private:
  void BuildChoices();
  int AddCone(int root, const Cut& cut);
  void BuildIndex();
  size_t FirstBelow(int minRoot) const;
  void Search(int lastFree);
  void AddFixers(int bad, int fix, std::vector<int>& cands);
  void AddAttached(size_t start, std::vector<int>& cands);
  void AddFree(size_t start, std::vector<int>& cands);
  void TryAll(const std::vector<int>& cands, int fFree, int lastFree);
  void Try(int idx, int lastFree);
  int Fits(const Choice& ch) const;
  void Push(int idx);
  void Pop();
  int HasFreePath(int u);
  int LeavesIrredundant();
  int LargestBadNode(int* pFix) const;
  void Record();

  Abc_Ntk_t* pNtk_;
  int k_, l_;
  std::vector<Lsv_KlCut_t>& result_;

  std::vector<Choice> choices_;   // sorted by root, descending
  std::vector<int> conePool_;
  std::vector<char> selfContained_;  // cone is fanout-free on its own
  int maxCone_ = 0;               // largest cone of any choice
  std::vector<int> bySize_[kMaxLeaves + 1];  // choices with that many leaves
  std::vector<std::vector<int> > byLeaf_;    // choices having that leaf
  std::vector<std::vector<int> > byCone_;    // choices whose cone has the node
  std::vector<int> selfList_;     // self-contained choices
  std::vector<std::vector<int> > selfBySize_;  // ... by cone size
  std::vector<int> candMark_;
  int candId_ = 0;
  std::vector<int> cands_[8];     // candidate list per depth

  // Search state.
  std::vector<int> inCut_;   // number of picked cones holding the node
  std::vector<int> isLeaf_;  // number of picked cuts holding the node
  std::vector<char> isRoot_;
  int cutSize_ = 0;          // |V| + |interior|
  Cut leaves_;               // U
  std::vector<Cut> savedLeaves_;
  std::vector<int> picked_;  // indices into choices_

  // Scratch space for traversals.
  std::vector<int> mark_;
  int markId_ = 0;
  std::vector<int> stack_;

  int best_ = 0;
};

int KlSearch::Run(int fVerbose) {
  int nObj = Abc_NtkObjNumMax(pNtk_);
  inCut_.assign(nObj, 0);
  isLeaf_.assign(nObj, 0);
  isRoot_.assign(nObj, 0);
  mark_.assign(nObj, 0);
  leaves_.n = 0;
  leaves_.sig = 0;

  abctime clk = Abc_Clock();
  BuildChoices();
  BuildIndex();
  if (fVerbose) {
    fprintf(stderr, "%d root choices, cut enumeration %.2f s\n",
            (int)choices_.size(), 1.0 * (Abc_Clock() - clk) / CLOCKS_PER_SEC);
  }

  // Any single fanout-free cone with irredundant leaves is a KL cut, so the
  // largest one is a safe starting bound.
  for (size_t j = 0; j < selfList_.size(); ++j) {
    Push(selfList_[j]);
    if (cutSize_ > best_ && LeavesIrredundant()) {
      best_ = cutSize_;
    }
    Pop();
  }
  result_.clear();
  Search(1 << 30);
  std::sort(result_.begin(), result_.end());
  result_.erase(std::unique(result_.begin(), result_.end()), result_.end());
  return result_.empty() ? 0 : best_;
}

void KlSearch::BuildChoices() {
  int nObj = Abc_NtkObjNumMax(pNtk_);
  std::vector<std::vector<Cut> > sets(nObj);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk_, pObj, i) {
    sets[Abc_ObjId(pObj)].push_back(Unit(Abc_ObjId(pObj)));
  }
  Cut empty;
  empty.n = 0;
  empty.sig = 0;
  sets[Abc_ObjId(Abc_AigConst1(pNtk_))].push_back(empty);

  // In a strashed AIG a fanin always has a smaller ID, so one pass in ID
  // order sees the fanins first.
  std::vector<Cut> merged, kept;
  Cut c;
  Abc_AigForEachAnd(pNtk_, pObj, i) {
    int id = Abc_ObjId(pObj);
    const std::vector<Cut>& s0 = sets[Abc_ObjFaninId0(pObj)];
    const std::vector<Cut>& s1 = sets[Abc_ObjFaninId1(pObj)];
    merged.clear();
    for (size_t a = 0; a < s0.size(); ++a) {
      for (size_t b = 0; b < s1.size(); ++b) {
        if (Merge(s0[a], s1[b], k_, c)) {
          merged.push_back(c);
        }
      }
    }
    std::sort(merged.begin(), merged.end(), CutLess);
    merged.erase(std::unique(merged.begin(), merged.end(), CutEqual),
                 merged.end());
    // Smaller cuts come first, so a dominating cut is always seen first.
    kept.clear();
    for (size_t a = 0; a < merged.size(); ++a) {
      int dominated = 0;
      for (size_t b = 0; b < kept.size() && !dominated; ++b) {
        dominated = kept[b].n < merged[a].n && IsSubset(kept[b], merged[a]);
      }
      if (!dominated) {
        kept.push_back(merged[a]);
      }
    }

    std::vector<Cut>& self = sets[id];
    self.push_back(Unit(id));
    for (size_t a = 0; a < kept.size(); ++a) {
      if (AddCone(id, kept[a])) {
        self.push_back(kept[a]);
      }
    }
  }
  std::reverse(choices_.begin(), choices_.end());
  std::reverse(selfContained_.begin(), selfContained_.end());
}

// Adds (root, cut) as a choice if the root reaches every leaf.
int KlSearch::AddCone(int root, const Cut& cut) {
  int leafMark = ++markId_;
  for (int j = 0; j < cut.n; ++j) {
    mark_[cut.leaf[j]] = leafMark;
  }
  int seenMark = ++markId_;

  size_t beg = conePool_.size();
  int nReached = 0;
  stack_.clear();
  stack_.push_back(root);
  mark_[root] = seenMark;
  while (!stack_.empty()) {
    int id = stack_.back();
    stack_.pop_back();
    conePool_.push_back(id);
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, id);
    Abc_Obj_t* pFanin;
    int j;
    Abc_ObjForEachFanin(pObj, pFanin, j) {
      int f = Abc_ObjId(pFanin);
      if (mark_[f] == leafMark) {
        mark_[f] = seenMark;
        ++nReached;
      } else if (mark_[f] != seenMark) {
        mark_[f] = seenMark;
        if (!Abc_ObjIsCi(pFanin) && !Abc_AigNodeIsConst(pFanin)) {
          stack_.push_back(f);
        }
      }
    }
  }
  if (nReached != cut.n) {
    conePool_.resize(beg);
    return 0;
  }
  Choice ch;
  ch.root = root;
  ch.cut = cut;
  ch.coneBeg = (int)beg;
  ch.coneLen = (int)(conePool_.size() - beg);
  choices_.push_back(ch);

  // Every node of the cone now carries seenMark (the leaves too).
  char self = 1;
  for (int j = 1; j < ch.coneLen && self; ++j) {  // conePool_[beg] is root
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, conePool_[beg + j]);
    Abc_Obj_t* pFanout;
    int f;
    Abc_ObjForEachFanout(pObj, pFanout, f) {
      int id = Abc_ObjId(pFanout);
      if (Abc_ObjIsCo(pFanout) || mark_[id] != seenMark ||
          std::binary_search(cut.leaf, cut.leaf + cut.n, id)) {
        self = 0;
        break;
      }
    }
  }
  selfContained_.push_back(self);
  return 1;
}

void KlSearch::BuildIndex() {
  size_t n = choices_.size();
  for (size_t x = 0; x < n; ++x) {
    maxCone_ = std::max(maxCone_, choices_[x].coneLen);
  }
  int nObj = Abc_NtkObjNumMax(pNtk_);
  byLeaf_.assign(nObj, std::vector<int>());
  byCone_.assign(nObj, std::vector<int>());
  for (size_t x = 0; x < n; ++x) {
    const Choice& ch = choices_[x];
    bySize_[ch.cut.n].push_back((int)x);
    for (int j = 0; j < ch.cut.n; ++j) {
      byLeaf_[ch.cut.leaf[j]].push_back((int)x);
    }
    for (int j = 0; j < ch.coneLen; ++j) {
      byCone_[conePool_[ch.coneBeg + j]].push_back((int)x);
    }
    if (selfContained_[x]) {
      selfList_.push_back((int)x);
    }
  }
  selfBySize_.assign(maxCone_ + 1, std::vector<int>());
  for (size_t j = 0; j < selfList_.size(); ++j) {
    selfBySize_[choices_[selfList_[j]].coneLen].push_back(selfList_[j]);
  }
  candMark_.assign(n, 0);
}

// The first choice whose root is smaller than minRoot.
size_t KlSearch::FirstBelow(int minRoot) const {
  size_t lo = 0, hi = choices_.size();
  while (lo < hi) {
    size_t mid = (lo + hi) / 2;
    if (choices_[mid].root >= minRoot) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}

void KlSearch::Search(int lastFree) {
  int left = l_ - (int)picked_.size();
  int bad = -1, fix = -1;
  if (!picked_.empty()) {
    bad = LargestBadNode(&fix);
    if (bad < 0) {
      Record();
    }
  }
  if (left == 0 || cutSize_ + left * maxCone_ < best_) {
    return;
  }
  std::vector<int>& cands = cands_[picked_.size()];
  cands.clear();
  ++candId_;
  if (bad >= 0) {
    AddFixers(bad, fix, cands);
    TryAll(cands, 0, lastFree);
    return;
  }
  size_t start = FirstBelow(lastFree);
  if (left == 1) {
    // The last root must leave no bad node: its cone is fanout-free on its
    // own, or it overlaps the partial cut. Only cones large enough to reach
    // the best size are of interest.
    for (int c = std::max(1, best_ - cutSize_); c <= maxCone_; ++c) {
      const std::vector<int>& list = selfBySize_[c];
      for (std::vector<int>::const_iterator it =
               std::lower_bound(list.begin(), list.end(), (int)start);
           it != list.end(); ++it) {
        cands.push_back(*it);
      }
    }
    AddAttached(start, cands);
  } else {
    AddFree(start, cands);
  }
  TryAll(cands, 1, lastFree);
}

// Roots that repair the bad node: the node itself, or (if all its outside
// fanouts can still join the cut) a cone holding the outside fanout fix.
void KlSearch::AddFixers(int bad, int fix, std::vector<int>& cands) {
  for (size_t idx = FirstBelow(bad + 1); idx < FirstBelow(bad); ++idx) {
    candMark_[idx] = candId_;
    cands.push_back((int)idx);
  }
  if (fix >= 0) {
    const std::vector<int>& list = byCone_[fix];
    for (size_t j = 0; j < list.size(); ++j) {
      if (candMark_[list[j]] != candId_) {
        candMark_[list[j]] = candId_;
        cands.push_back(list[j]);
      }
    }
  }
}

// Choices below the last free root whose cone overlaps the partial cut and
// that are not self-contained (those are already in the list).
void KlSearch::AddAttached(size_t start, std::vector<int>& cands) {
  for (size_t p = 0; p < picked_.size(); ++p) {
    const Choice& ch = choices_[picked_[p]];
    for (int j = 0; j < ch.coneLen; ++j) {
      const std::vector<int>& list = byCone_[conePool_[ch.coneBeg + j]];
      for (std::vector<int>::const_iterator it =
               std::lower_bound(list.begin(), list.end(), (int)start);
           it != list.end(); ++it) {
        if (!selfContained_[*it] && candMark_[*it] != candId_) {
          candMark_[*it] = candId_;
          cands.push_back(*it);
        }
      }
    }
  }
}

// Any choice below the last free root that may still fit into k leaves.
void KlSearch::AddFree(size_t start, std::vector<int>& cands) {
  int budget = k_ - leaves_.n;
  if (leaves_.n == 0 || budget >= 2) {
    for (size_t idx = start; idx < choices_.size(); ++idx) {
      cands.push_back((int)idx);
    }
    return;
  }
  // A cut with more leaves than the budget must share a leaf with U.
  for (int s = 1; s <= budget; ++s) {
    const std::vector<int>& list = bySize_[s];
    for (std::vector<int>::const_iterator it =
             std::lower_bound(list.begin(), list.end(), (int)start);
         it != list.end(); ++it) {
      candMark_[*it] = candId_;
      cands.push_back(*it);
    }
  }
  for (int j = 0; j < leaves_.n; ++j) {
    const std::vector<int>& list = byLeaf_[leaves_.leaf[j]];
    for (std::vector<int>::const_iterator it =
             std::lower_bound(list.begin(), list.end(), (int)start);
         it != list.end(); ++it) {
      if (candMark_[*it] != candId_) {
        candMark_[*it] = candId_;
        cands.push_back(*it);
      }
    }
  }
}

// A free root becomes the new bound on later free roots; a fixer does not.
void KlSearch::TryAll(const std::vector<int>& cands, int fFree, int lastFree) {
  int rest = (l_ - (int)picked_.size() - 1) * maxCone_;
  for (size_t j = 0; j < cands.size(); ++j) {
    const Choice& ch = choices_[cands[j]];
    // The new cone plus the most that later roots could add.
    if (cutSize_ + ch.coneLen + rest < best_) {
      continue;
    }
    Try(cands[j], fFree ? ch.root : lastFree);
  }
}

void KlSearch::Try(int idx, int lastFree) {
  if (!Fits(choices_[idx])) {
    return;
  }
  Push(idx);
  // A redundant leaf stays redundant when more leaves are added.
  if (LeavesIrredundant()) {
    Search(lastFree);
  }
  Pop();
}

int KlSearch::Fits(const Choice& ch) const {
  if (isRoot_[ch.root]) {
    return 0;  // a fixer may already be a root
  }
  int nNew = 0;
  for (int j = 0; j < ch.cut.n; ++j) {
    int u = ch.cut.leaf[j];
    if (isRoot_[u]) {
      return 0;  // U and V must be disjoint
    }
    if (!isLeaf_[u]) {
      if (inCut_[u]) {
        return 0;  // it would cut into an earlier cone
      }
      ++nNew;
    }
  }
  if (leaves_.n + nNew > k_) {
    return 0;
  }
  const int* cone = &conePool_[ch.coneBeg];
  for (int j = 0; j < ch.coneLen; ++j) {
    if (isLeaf_[cone[j]]) {
      return 0;  // an earlier leaf would cut into this cone
    }
  }
  return 1;
}

void KlSearch::Push(int idx) {
  const Choice& ch = choices_[idx];
  picked_.push_back(idx);
  isRoot_[ch.root] = 1;
  const int* cone = &conePool_[ch.coneBeg];
  for (int j = 0; j < ch.coneLen; ++j) {
    if (inCut_[cone[j]]++ == 0) {
      ++cutSize_;
    }
  }
  for (int j = 0; j < ch.cut.n; ++j) {
    ++isLeaf_[ch.cut.leaf[j]];
  }
  savedLeaves_.push_back(leaves_);
  Merge(savedLeaves_.back(), ch.cut, k_, leaves_);
}

void KlSearch::Pop() {
  const Choice& ch = choices_[picked_.back()];
  picked_.pop_back();
  isRoot_[ch.root] = 0;
  const int* cone = &conePool_[ch.coneBeg];
  for (int j = 0; j < ch.coneLen; ++j) {
    if (--inCut_[cone[j]] == 0) {
      --cutSize_;
    }
  }
  for (int j = 0; j < ch.cut.n; ++j) {
    --isLeaf_[ch.cut.leaf[j]];
  }
  leaves_ = savedLeaves_.back();
  savedLeaves_.pop_back();
}

// (K3): leaf u is not redundant iff it has a path to a PI that avoids the
// other leaves (that some root reaches u is already guaranteed).
int KlSearch::HasFreePath(int u) {
  Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, u);
  if (Abc_ObjIsCi(pObj)) {
    return 1;
  }
  int seen = ++markId_;
  stack_.clear();
  stack_.push_back(u);
  mark_[u] = seen;
  while (!stack_.empty()) {
    pObj = Abc_NtkObj(pNtk_, stack_.back());
    stack_.pop_back();
    Abc_Obj_t* pFanin;
    int j;
    Abc_ObjForEachFanin(pObj, pFanin, j) {
      int f = Abc_ObjId(pFanin);
      if (mark_[f] == seen || isLeaf_[f]) {
        continue;
      }
      mark_[f] = seen;
      if (Abc_ObjIsCi(pFanin)) {
        return 1;
      }
      if (!Abc_AigNodeIsConst(pFanin)) {
        stack_.push_back(f);
      }
    }
  }
  return 0;
}

int KlSearch::LeavesIrredundant() {
  for (int j = 0; j < leaves_.n; ++j) {
    if (!HasFreePath(leaves_.leaf[j])) {
      return 0;
    }
  }
  return 1;
}

// (K4): the largest bad interior node (a fanout outside the cut or a PO), or
// -1 if there is none. *pFix is the outside fanout of that node a later cone
// should contain, or -1 if only making the node itself a root can repair it
// (it drives a PO, or an outside fanout is a leaf and can never join the cut).
int KlSearch::LargestBadNode(int* pFix) const {
  int bad = -1;
  for (size_t p = 0; p < picked_.size(); ++p) {
    const Choice& ch = choices_[picked_[p]];
    const int* cone = &conePool_[ch.coneBeg];
    for (int j = 0; j < ch.coneLen; ++j) {
      int w = cone[j];
      if (isRoot_[w] || w <= bad) {
        continue;
      }
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, w);
      Abc_Obj_t* pFanout;
      int f;
      Abc_ObjForEachFanout(pObj, pFanout, f) {
        if (Abc_ObjIsCo(pFanout) || !inCut_[Abc_ObjId(pFanout)]) {
          bad = w;
          break;
        }
      }
    }
  }
  *pFix = -1;
  if (bad < 0) {
    return bad;
  }
  // Pick the outside fanout held by the fewest cones.
  Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, bad);
  Abc_Obj_t* pFanout;
  int f;
  Abc_ObjForEachFanout(pObj, pFanout, f) {
    int id = Abc_ObjId(pFanout);
    if (Abc_ObjIsCo(pFanout) || isLeaf_[id]) {
      *pFix = -1;
      break;
    }
    if (!inCut_[id] &&
        (*pFix < 0 || byCone_[id].size() < byCone_[*pFix].size())) {
      *pFix = id;
    }
  }
  return bad;
}

void KlSearch::Record() {
  if (cutSize_ < best_) {
    return;
  }
  if (cutSize_ > best_) {
    best_ = cutSize_;
    result_.clear();
  }
  Lsv_KlCut_t cut;
  for (size_t p = 0; p < picked_.size(); ++p) {
    cut.roots.push_back(choices_[picked_[p]].root);
  }
  std::sort(cut.roots.begin(), cut.roots.end());
  cut.leaves.assign(leaves_.leaf, leaves_.leaf + leaves_.n);
  result_.push_back(cut);
}

}  // namespace

int Lsv_NtkMaxKlCuts(Abc_Ntk_t* pNtk, int k, int l,
                     std::vector<Lsv_KlCut_t>& result, int fVerbose) {
  KlSearch search(pNtk, k, l, result);
  return search.Run(fVerbose);
}
