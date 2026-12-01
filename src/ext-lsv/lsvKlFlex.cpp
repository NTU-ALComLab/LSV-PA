#include "lsvCut.h"

#include "proof/fra/fra.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <set>
#include <vector>

namespace {

const int kMaxLeaves = 6;

struct KlCut {
  std::vector<int> V, U;  // Sorted node IDs of the roots and the leaves.
  bool operator<(const KlCut& o) const {
    return V != o.V ? V < o.V : U < o.U;
  }
};

void PrintIds(const std::vector<int>& ids) {
  for (size_t i = 0; i < ids.size(); ++i)
    printf(i ? " %d" : "%d", ids[i]);
}

// ---------------------------------------------------------------------------
// Small sorted leaf sets
// ---------------------------------------------------------------------------

struct Cut {
  int n = 0;
  int leaf[kMaxLeaves];
  uint64_t sig = 0;  // Bloom signature for fast subset rejection.
};

uint64_t LeafSig(int id) { return UINT64_C(1) << (id & 63); }

Cut UnitCut(int id) {
  Cut c;
  c.n = 1;
  c.leaf[0] = id;
  c.sig = LeafSig(id);
  return c;
}

bool CutHas(const Cut& c, int id) {
  if (!(c.sig & LeafSig(id))) return false;
  for (int i = 0; i < c.n; ++i)
    if (c.leaf[i] == id) return true;
  return false;
}

// Whether a is a subset of b.
bool CutSubset(const Cut& a, const Cut& b) {
  if (a.n > b.n || (a.sig & ~b.sig)) return false;
  int j = 0;
  for (int i = 0; i < a.n; ++i) {
    while (j < b.n && b.leaf[j] < a.leaf[i]) ++j;
    if (j == b.n || b.leaf[j] != a.leaf[i]) return false;
    ++j;
  }
  return true;
}

// out = a U b; fails if the union has more than k leaves.
bool CutMerge(const Cut& a, const Cut& b, int k, Cut& out) {
  int i = 0, j = 0;
  out.n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j == b.n || (i < a.n && a.leaf[i] < b.leaf[j]))
      x = a.leaf[i++];
    else if (i == a.n || b.leaf[j] < a.leaf[i])
      x = b.leaf[j++];
    else
      x = a.leaf[i++], ++j;
    if (out.n == k) return false;
    out.leaf[out.n++] = x;
  }
  out.sig = a.sig | b.sig;
  return true;
}

// Adds m to a list of pairwise non-dominated cuts.
void AddCut(std::vector<Cut>& list, const Cut& m) {
  for (const Cut& e : list)
    if (CutSubset(e, m)) return;
  list.erase(std::remove_if(list.begin(), list.end(),
                            [&](const Cut& e) { return CutSubset(m, e); }),
             list.end());
  list.push_back(m);
}

// Traversal marks that are reset in O(1).
class Marks {
 public:
  explicit Marks(int n) : mark_(n, 0) {}
  void Next() { ++cur_; }
  bool Has(int id) const { return mark_[id] == cur_; }
  void Set(int id) { mark_[id] = cur_; }
  bool TestAndSet(int id) {
    if (mark_[id] == cur_) return true;
    mark_[id] = cur_;
    return false;
  }

 private:
  std::vector<unsigned> mark_;
  unsigned cur_ = 0;
};

// ---------------------------------------------------------------------------
// Checking (K1)-(K4) of a candidate
// ---------------------------------------------------------------------------

class KlChecker {
 public:
  explicit KlChecker(Abc_Ntk_t* pNtk)
      : pNtk_(pNtk), inU_(Abc_NtkObjNumMax(pNtk)), inV_(inU_),
        inI_(inU_), visit_(inU_) {}

  // Number of nodes reached from the roots before the leaves.
  int ConeSize(int root, const Cut& U) {
    std::vector<int> V(1, root);
    int nInterior = Traverse(V, U, nullptr);
    return nInterior < 0 ? -1 : 1 + nInterior;
  }

  // Returns the size |V| + |I(U, V)|, or -1 if (K2) fails. *pValid is set
  // only if the size is at least minSize; smaller candidates are not checked.
  int Evaluate(const std::vector<int>& V, const Cut& U, int minSize,
               bool* pValid) {
    *pValid = false;
    int nReached = 0;
    int nInterior = Traverse(V, U, &nReached);
    if (nInterior < 0) return -1;
    int size = (int)V.size() + nInterior;
    if (size < minSize) return size;
    // (K1) U and V are disjoint (inV_ is set by Traverse).
    for (int i = 0; i < U.n; ++i)
      if (inV_.Has(U.leaf[i])) return size;
    // (K3) Every leaf is reached from a root ...
    if (nReached != U.n) return size;
    // (K4) Interior nodes only feed interior nodes or roots, never a PO.
    inI_.Next();
    for (int w : interior_) inI_.Set(w);
    for (int w : interior_) {
      Abc_Obj_t *pObj = Abc_NtkObj(pNtk_, w), *pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) {
        if (Abc_ObjIsCo(pFanout)) return size;
        int fid = Abc_ObjId(pFanout);
        if (!inI_.Has(fid) && !inV_.Has(fid)) return size;
      }
    }
    // (K3) ... and continues to a PI without passing another leaf.
    for (int i = 0; i < U.n; ++i)
      if (!ReachesPiAvoidingLeaves(Abc_NtkObj(pNtk_, U.leaf[i]))) return size;
    *pValid = true;
    return size;
  }

 private:
  // (K2) Traverses from V towards the PIs and stops at U. Roots inside the
  // cone of another root are passed through. Returns the interior size, or
  // -1 if a PI is reached without passing a leaf.
  int Traverse(const std::vector<int>& V, const Cut& U, int* pReached) {
    inU_.Next();
    for (int i = 0; i < U.n; ++i) inU_.Set(U.leaf[i]);
    inV_.Next();
    for (int v : V) inV_.Set(v);
    visit_.Next();
    interior_.clear();
    int nReached = 0;
    stack_.clear();
    for (int v : V) stack_.push_back(Abc_NtkObj(pNtk_, v));
    while (!stack_.empty()) {
      Abc_Obj_t* p = stack_.back();
      stack_.pop_back();
      int id = Abc_ObjId(p);
      if (visit_.TestAndSet(id)) continue;
      if (inU_.Has(id)) {
        ++nReached;
        continue;
      }
      if (Abc_ObjIsCi(p)) return -1;
      if (Abc_AigNodeIsConst(p)) continue;
      if (!inV_.Has(id)) interior_.push_back(id);
      stack_.push_back(Abc_ObjFanin0(p));
      stack_.push_back(Abc_ObjFanin1(p));
    }
    if (pReached) *pReached = nReached;
    return (int)interior_.size();
  }

  // Pushes the fanins of p so that the one closer to a PI is popped first.
  void PushFanins(Abc_Obj_t* p) {
    Abc_Obj_t *p0 = Abc_ObjFanin0(p), *p1 = Abc_ObjFanin1(p);
    if (dist_[Abc_ObjId(p0)] < dist_[Abc_ObjId(p1)]) std::swap(p0, p1);
    stack_.push_back(p0);
    stack_.push_back(p1);
  }

  // Uses inU_ as set by the last Traverse. The search heads for the closest
  // PI first, which usually finds a path after a few steps even in deep
  // arithmetic logic.
  bool ReachesPiAvoidingLeaves(Abc_Obj_t* pLeaf) {
    if (Abc_ObjIsCi(pLeaf)) return true;
    visit_.Next();
    stack_.clear();
    PushFanins(pLeaf);
    while (!stack_.empty()) {
      Abc_Obj_t* p = stack_.back();
      stack_.pop_back();
      int id = Abc_ObjId(p);
      if (inU_.Has(id) || visit_.TestAndSet(id)) continue;
      if (Abc_ObjIsCi(p)) return true;
      if (Abc_AigNodeIsConst(p)) continue;
      PushFanins(p);
    }
    return false;
  }

 public:
  // Distance from each node to its closest PI (fanins before fanouts).
  void ComputeDistances(const std::vector<Abc_Obj_t*>& topo) {
    const int kFar = 1 << 30;
    dist_.assign(Abc_NtkObjNumMax(pNtk_), kFar);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i) dist_[Abc_ObjId(pObj)] = 0;
    for (Abc_Obj_t* p : topo)
      dist_[Abc_ObjId(p)] = 1 + std::min(dist_[Abc_ObjFaninId0(p)],
                                         dist_[Abc_ObjFaninId1(p)]);
  }

 private:
  Abc_Ntk_t* pNtk_;
  std::vector<int> dist_;
  Marks inU_, inV_, inI_, visit_;
  std::vector<int> interior_;
  std::vector<Abc_Obj_t*> stack_;
};

// ---------------------------------------------------------------------------
// Enumerating maximum KL cuts
// ---------------------------------------------------------------------------
//
// Let S = V + I(U, V) be the nodes inside a KL cut. U consists of the fanins
// of S outside S, and by (K4) every output of S (a node that has a fanout
// outside S, drives a PO, or has no fanout) is a root. Every node of S reaches
// an output inside S, so S is determined by its outputs and U, and any other
// nodes of S may be added as roots without changing U or the size. Hence:
//
//  1. Enumerate the connected sets S with at most k leaves and l outputs. S is
//     the union of the cones of its outputs. The leaves that an output v
//     reaches first form a minimal cut of v (by (K3)), so only minimal cuts
//     ("items") are needed. Starting from the output with the largest item,
//     pick a node w of the current set whose fanout f is outside the set:
//     either w is an output, or f belongs to the cone of a further output. If
//     f is a PO, or if no cut of f fits to the leaves of the current set, w
//     must be an output.
//  2. A general S is a union of connected sets ("pieces") with disjoint nodes;
//     both the sizes and the numbers of outputs add up. Combine pieces by
//     branch and bound, in order of decreasing size.
//  3. Add up to l - |outputs| other nodes of S as roots in all ways.
//
// Pieces are enumerated by their number of outputs L = 1..l, and those that
// cannot reach the best known size with l - L more outputs are dropped.

struct Item {
  int root;
  int vol;  // Number of nodes from the root down to the cut.
  Cut cut;
};

struct Piece {
  int size, nOuts;
  int outs[4];
  Cut cut;
};

class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* pNtk, int k, int l)
      : pNtk_(pNtk), k_(k), l_(l), checker_(pNtk),
        rank_(Abc_NtkObjNumMax(pNtk), -1), inS_(Abc_NtkObjNumMax(pNtk)),
        visit_(Abc_NtkObjNumMax(pNtk)) {
    EnumerateItems();
  }

  std::vector<KlCut> Run() {
    for (int L = 1; L <= l_; ++L) {
      // Also raises the best known size, which prunes the enumeration. A
      // piece with l outputs is never combined, so the last call is complete.
      if (L > 1) CombinePieces();
      EnumeratePieces(L);
    }
    std::set<KlCut> cuts;
    for (const KlCut& cut : maxSets_) AddExtraRoots(cut, cuts);
    return std::vector<KlCut>(cuts.begin(), cuts.end());
  }

 private:
  void EnumerateItems() {
    int nObjs = Abc_NtkObjNumMax(pNtk_);
    std::vector<std::vector<Cut>> cuts(nObjs);
    cuts[Abc_ObjId(Abc_AigConst1(pNtk_))].push_back(Cut());
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i)
      cuts[Abc_ObjId(pObj)].push_back(UnitCut(Abc_ObjId(pObj)));

    Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk_, 1);  // Fanins before fanouts.
    Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
      rank_[Abc_ObjId(pObj)] = (int)topo_.size();
      topo_.push_back(pObj);
    }
    Vec_PtrFree(vNodes);
    checker_.ComputeDistances(topo_);

    byLeaf_.resize(nObjs);
    for (Abc_Obj_t* p : topo_) {
      int id = Abc_ObjId(p);
      std::vector<Cut>& list = cuts[id];
      for (const Cut& a : cuts[Abc_ObjFaninId0(p)])
        for (const Cut& b : cuts[Abc_ObjFaninId1(p)]) {
          Cut m;
          if (CutMerge(a, b, k_, m)) AddCut(list, m);
        }
      firstItem_.push_back((int)items_.size());
      for (const Cut& c : list) {
        int vol = checker_.ConeSize(id, c);
        assert(vol > 0);
        for (int j = 0; j < c.n; ++j)
          byLeaf_[c.leaf[j]].push_back((int)items_.size());
        items_.push_back(Item{id, vol, c});
      }
      list.push_back(UnitCut(id));  // Only used by the fanouts.
    }
    firstItem_.push_back((int)items_.size());
    for (int p = 0; p < (int)items_.size(); ++p) byVol_.push_back(p);
    std::stable_sort(byVol_.begin(), byVol_.end(), [this](int a, int b) {
      return items_[a].vol > items_[b].vol;
    });
  }

  // --- Step 1: connected sets with exactly L outputs ---

  // Upper bound on the size added by pieces with r outputs in total, or -1
  // if it is not known yet.
  int RestBound(int r, int L) const {
    if (r >= L) return r == 0 ? 0 : -1;
    int bound = 0;
    for (int o = 1; o <= r; ++o)
      bound = std::max(bound, maxPiece_[o] + RestBound(r - o, L));
    return bound;
  }

  void EnumeratePieces(int L) {
    rest_ = RestBound(l_ - L, L);
    nOuts_ = L;
    // The start is the output with the largest item.
    for (int p : byVol_) {
      if (rest_ >= 0 && L * items_[p].vol + rest_ < best_) break;
      startItem_ = p;
      volLimit_ = items_[p].vol;
      visited_.clear();
      Grow(std::vector<int>(1, items_[p].root), items_[p].cut);
    }
  }

  // Whether item p comes after the start in byVol_.
  bool IsAllowed(int p) const {
    return items_[p].vol != volLimit_ ? items_[p].vol < volLimit_
                                      : p > startItem_;
  }

  // Collects the nodes from id down to U, marked in the given marks.
  void Collect(int id, const Cut& U, Marks& marks, std::vector<int>& nodes) {
    size_t pos = nodes.size();
    if (!marks.TestAndSet(id)) nodes.push_back(id);
    for (; pos < nodes.size(); ++pos) {
      Abc_Obj_t* p = Abc_NtkObj(pNtk_, nodes[pos]);
      int fanins[2] = {Abc_ObjFaninId0(p), Abc_ObjFaninId1(p)};
      for (int f : fanins)
        if (rank_[f] >= 0 && !CutHas(U, f) && !marks.TestAndSet(f))
          nodes.push_back(f);
    }
  }

  // The leaves that node id of the current set reaches first.
  Cut LeavesOf(int id, const Cut& U) {
    visit_.Next();
    std::vector<int> nodes;
    Collect(id, U, visit_, nodes);
    std::vector<int> leaves;
    for (int w : nodes) {
      Abc_Obj_t* p = Abc_NtkObj(pNtk_, w);
      int fanins[2] = {Abc_ObjFaninId0(p), Abc_ObjFaninId1(p)};
      for (int f : fanins)
        if (CutHas(U, f)) leaves.push_back(f);
    }
    std::sort(leaves.begin(), leaves.end());
    leaves.erase(std::unique(leaves.begin(), leaves.end()), leaves.end());
    Cut c;
    c.n = (int)leaves.size();
    for (int i = 0; i < c.n; ++i) {
      c.leaf[i] = leaves[i];
      c.sig |= LeafSig(leaves[i]);
    }
    return c;
  }

  // Whether the set (marked in inS_, leaves U) has w as an output.
  bool IsOutput(int w) const {
    Abc_Obj_t *p = Abc_NtkObj(pNtk_, w), *pFanout;
    if (Abc_ObjFanoutNum(p) == 0) return true;
    int j;
    Abc_ObjForEachFanout(p, pFanout, j)
      if (Abc_ObjIsCo(pFanout) || !inS_.Has(Abc_ObjId(pFanout))) return true;
    return false;
  }

  // T: outputs chosen so far (sorted), U: their leaves.
  void Grow(const std::vector<int>& T, const Cut& U) {
    std::vector<int> key(T);
    key.push_back(-1);
    key.insert(key.end(), U.leaf, U.leaf + U.n);
    if (!visited_.insert(key).second) return;

    inS_.Next();
    std::vector<int> nodes;
    for (int t : T) Collect(t, U, inS_, nodes);
    const int slots = nOuts_ - (int)T.size();
    const int size = (int)nodes.size();
    if (rest_ >= 0 && size + slots * volLimit_ + rest_ < best_) return;

    // Nodes that must be outputs, and one open node with its fanout.
    std::vector<int> forced;
    int open = -1, openFanout = -1;
    for (int w : nodes) {
      if (std::find(T.begin(), T.end(), w) != T.end()) continue;
      Abc_Obj_t* pFanout;
      int j, outside = -1;
      bool must = false;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk_, w), pFanout, j) {
        int f = Abc_ObjId(pFanout);
        if (!Abc_ObjIsCo(pFanout) && inS_.Has(f)) continue;
        // Leaves are outside for good.
        if (Abc_ObjIsCo(pFanout) || CutHas(U, f)) {
          must = true;
          break;
        }
        if (slots > 0 && !CanContain(f, U)) {
          must = true;
          break;
        }
        outside = f;
      }
      if (must) {
        forced.push_back(w);
        if ((int)forced.size() > slots) return;
      } else if (outside >= 0 && open < 0) {
        open = w;
        openFanout = outside;
      }
    }
    if (!forced.empty()) {
      std::vector<int> T2(T);
      T2.insert(T2.end(), forced.begin(), forced.end());
      std::sort(T2.begin(), T2.end());
      Grow(T2, U);
      return;
    }
    if (open >= 0) {
      if (slots == 0) return;
      std::vector<int> next;
      FindItems(open, openFanout, U, size, slots, next);
      std::vector<int> T2(T);
      T2.push_back(open);
      std::sort(T2.begin(), T2.end());
      Grow(T2, U);
      for (int p : next) Join(T, U, p);
      return;
    }
    if (slots == 0) {
      for (int t : T)
        if (!IsOutput(t)) return;  // Found from its actual outputs instead.
      AddPiece(T, U, size);
      return;
    }
    // Closed: a larger connected set contains an outside fanout of some t.
    std::vector<int> next;
    for (int t : T) {
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk_, t), pFanout, j) {
        int f = Abc_ObjId(pFanout);
        if (!Abc_ObjIsCo(pFanout) && !inS_.Has(f) && !CutHas(U, f) &&
            CanContain(f, U))
          FindItems(t, f, U, size, slots, next);
      }
    }
    std::sort(next.begin(), next.end());
    next.erase(std::unique(next.begin(), next.end()), next.end());
    for (int p : next) Join(T, U, p);
  }

  // Whether a set that extends the current one can contain f: the leaves f
  // reaches first would form a minimal cut of f that fits to U.
  bool CanContain(int f, const Cut& U) const {
    for (int p = firstItem_[rank_[f]]; p < firstItem_[rank_[f] + 1]; ++p) {
      const Cut& cut = items_[p].cut;
      Cut merged;
      if (!CutMerge(U, cut, k_, merged)) continue;
      bool ok = true;
      for (int i = 0; i < cut.n && ok; ++i) ok = !inS_.Has(cut.leaf[i]);
      if (ok) return true;
    }
    return false;
  }

  // Items that fit to the current set (marked in inS_, leaves U) and whose
  // cone contains the outside fanout f of node w of the set.
  void FindItems(int w, int f, const Cut& U, int size, int slots,
                 std::vector<int>& out) {
    Cut need = LeavesOf(w, U);  // Every such item has these leaves.
    const std::vector<int>* list = nullptr;
    for (int i = 0; i < need.n; ++i)
      if (!list || byLeaf_[need.leaf[i]].size() < list->size())
        list = &byLeaf_[need.leaf[i]];
    if (!list) return;
    // Items are numbered by the rank of their roots.
    auto it = std::lower_bound(list->begin(), list->end(),
                               firstItem_[rank_[f]]);
    for (; it != list->end(); ++it) {
      const Item& item = items_[*it];
      if (!IsAllowed(*it)) continue;
      Cut merged;
      if (!CutSubset(need, item.cut) || CutHas(U, item.root) ||
          !CutMerge(U, item.cut, k_, merged))
        continue;
      bool ok = true;
      for (int i = 0; i < item.cut.n && ok; ++i)
        ok = !inS_.Has(item.cut.leaf[i]);
      if (!ok) continue;
      visit_.Next();
      std::vector<int> cone;
      Collect(item.root, item.cut, visit_, cone);
      ok = visit_.Has(f);
      for (int i = 0; i < U.n && ok; ++i) ok = !visit_.Has(U.leaf[i]);
      if (!ok) continue;
      int newSize = size;
      for (int x : cone) newSize += !inS_.Has(x);
      if (rest_ >= 0 &&
          newSize + (slots - 1) * volLimit_ + rest_ < best_)
        continue;
      out.push_back(*it);
    }
  }

  void Join(const std::vector<int>& T, const Cut& U, int p) {
    Cut merged;
    CutMerge(U, items_[p].cut, k_, merged);
    std::vector<int> T2(T);
    T2.push_back(items_[p].root);
    std::sort(T2.begin(), T2.end());
    Grow(T2, merged);
  }

  void AddPiece(const std::vector<int>& T, const Cut& U, int size) {
    if (rest_ >= 0 && size + rest_ < best_) return;
    bool valid;
    int evaluated = checker_.Evaluate(T, U, 0, &valid);
    if (!valid) return;
    assert(evaluated == size);
    (void)evaluated;
    maxPiece_[nOuts_] = std::max(maxPiece_[nOuts_], size);
    Record(T, U, size);
    if (nOuts_ == l_) return;  // Cannot be combined.
    Piece piece;
    piece.size = size;
    piece.nOuts = nOuts_;
    std::copy(T.begin(), T.end(), piece.outs);
    piece.cut = U;
    pieces_.push_back(piece);
  }

  // --- Step 2: unions of pieces ---

  void CombinePieces() {
    for (int o = 1; o <= l_; ++o)
      maxPiece_[o] = std::max(maxPiece_[o], maxPiece_[o - 1]);
    std::stable_sort(
        pieces_.begin(), pieces_.end(),
        [](const Piece& a, const Piece& b) { return a.size > b.size; });
    bySize_.assign(kMaxLeaves + 1, std::vector<int>());
    byLeafSize_.assign(kMaxLeaves + 1, std::vector<std::vector<int>>(
                                           Abc_NtkObjNumMax(pNtk_)));
    for (int p = 0; p < (int)pieces_.size(); ++p) {
      const Cut& c = pieces_[p].cut;
      bySize_[c.n].push_back(p);
      for (int j = 0; j < c.n; ++j) byLeafSize_[c.n][c.leaf[j]].push_back(p);
    }
    seen_.clear();
    for (int d = 0; d < l_; ++d) seen_.emplace_back((int)pieces_.size() + 1);
    std::vector<int> V;
    Extend(0, -1, V, Cut(), 0);
  }

  // Adds pieces after position last to outputs V (leaves U, size A). A piece
  // with t leaves fits next to U only if it shares at least r = t + |U| - k
  // of them. If r <= 0 all pieces with t leaves are scanned; otherwise, by
  // pigeonhole, it suffices to scan the pieces containing one of the
  // |U| - r + 1 leaves of U with the shortest lists.
  void Extend(int depth, int last, std::vector<int>& V, const Cut& U, int A) {
    const int slots = l_ - (int)V.size();
    if (slots == 0) return;
    Marks& seen = seen_[depth];
    seen.Next();
    auto scan = [&](const std::vector<int>& list) {
      for (auto it = std::upper_bound(list.begin(), list.end(), last);
           it != list.end(); ++it) {
        if (A + SumBound(slots, pieces_[*it].size) < best_) break;
        if (!seen.TestAndSet(*it)) Choose(depth, *it, V, U, A);
      }
    };
    for (int t = 1; t <= k_; ++t) {
      int r = t + U.n - k_;
      if (r <= 0) {
        scan(bySize_[t]);
        continue;
      }
      const std::vector<std::vector<int>>& index = byLeafSize_[t];
      int order[kMaxLeaves];
      for (int i = 0; i < U.n; ++i) order[i] = U.leaf[i];
      std::sort(order, order + U.n, [&](int a, int b) {
        return index[a].size() < index[b].size();
      });
      for (int i = 0; i < U.n - r + 1; ++i) scan(index[order[i]]);
    }
  }

  // Largest total size of pieces with slots outputs, each of size <= limit.
  int SumBound(int slots, int limit) const {
    int bound = 0;
    for (int o = 1; o <= slots; ++o)
      bound = std::max(bound, std::min(limit, maxPiece_[o]) +
                                  SumBound(slots - o, limit));
    return bound;
  }

  void Choose(int depth, int p, std::vector<int>& V, const Cut& U, int A) {
    const Piece& piece = pieces_[p];
    const int slots = l_ - (int)V.size();
    if (piece.nOuts > slots) return;
    const int size = A + piece.size;
    if (size + SumBound(slots - piece.nOuts, piece.size) < best_) return;
    Cut merged;
    if (!CutMerge(U, piece.cut, k_, merged)) return;
    for (int i = 0; i < piece.nOuts; ++i)
      if (CutHas(U, piece.outs[i]) ||
          std::find(V.begin(), V.end(), piece.outs[i]) != V.end())
        return;
    for (int v : V)
      if (CutHas(piece.cut, v)) return;
    const size_t nOld = V.size();
    V.insert(V.end(), piece.outs, piece.outs + piece.nOuts);
    bool ok = true;
    if (nOld > 0) {
      // The size falls short if the pieces overlap or if one cuts through
      // the other; then the union is not made of these pieces.
      bool valid;
      ok = checker_.Evaluate(V, merged, size, &valid) == size;
      if (ok && valid) Record(V, merged, size);
    }
    if (ok) Extend(depth + 1, p, V, merged, size);
    V.resize(nOld);
  }

  void Record(const std::vector<int>& V, const Cut& U, int size) {
    if (size < best_) return;
    if (size > best_) {
      best_ = size;
      maxSets_.clear();
    }
    KlCut cut;
    cut.V = V;
    std::sort(cut.V.begin(), cut.V.end());
    cut.U.assign(U.leaf, U.leaf + U.n);
    maxSets_.insert(cut);
  }

  // --- Step 3: further roots ---

  void AddExtraRoots(const KlCut& cut, std::set<KlCut>& cuts) {
    Cut U;
    for (int u : cut.U) {
      U.leaf[U.n++] = u;
      U.sig |= LeafSig(u);
    }
    inS_.Next();
    std::vector<int> nodes, others;
    for (int v : cut.V) Collect(v, U, inS_, nodes);
    for (int w : nodes)
      if (!std::binary_search(cut.V.begin(), cut.V.end(), w))
        others.push_back(w);
    KlCut full = cut;
    AddSubsets(others, 0, full, cuts);
  }

  void AddSubsets(const std::vector<int>& others, size_t from, KlCut& cut,
                  std::set<KlCut>& cuts) {
    KlCut sorted = cut;
    std::sort(sorted.V.begin(), sorted.V.end());
    cuts.insert(sorted);
    if ((int)cut.V.size() == l_) return;
    for (size_t i = from; i < others.size(); ++i) {
      cut.V.push_back(others[i]);
      AddSubsets(others, i + 1, cut, cuts);
      cut.V.pop_back();
    }
  }

  Abc_Ntk_t* pNtk_;
  int k_, l_, best_ = 1;  // Every KL cut has size at least 1.
  KlChecker checker_;
  std::vector<Abc_Obj_t*> topo_;
  std::vector<int> rank_;                 // Position in topo_; -1: not an AND.
  std::vector<Item> items_;               // By rank of the root.
  std::vector<int> firstItem_;            // [rank] -> first item.
  std::vector<std::vector<int>> byLeaf_;  // [leaf] -> items.
  Marks inS_, visit_;
  int nOuts_ = 0, startItem_ = -1, volLimit_ = 0, rest_ = -1;
  std::vector<int> byVol_;  // Items by decreasing volume.
  std::set<std::vector<int>> visited_;  // States (T, U) of the current start.
  int maxPiece_[5] = {0, 0, 0, 0, 0};   // [number of outputs]
  std::vector<Piece> pieces_;
  std::vector<std::vector<int>> bySize_;                   // [t] -> pieces
  std::vector<std::vector<std::vector<int>>> byLeafSize_;  // [t][leaf]
  std::vector<Marks> seen_;  // Pieces already tried, per depth.
  std::set<KlCut> maxSets_;  // V holds the outputs only.
};

// ---------------------------------------------------------------------------
// Flexibility
// ---------------------------------------------------------------------------
//
// The question of Step 2 for a leaf value u and root values c is answered in
// three ways, cheapest first:
//  1. By (K2) the roots are functions of the leaves. Their values orig(u) are
//     always allowed once u is produced.
//  2. Simulation: a pattern with U = u proves that u is produced, and if
//     forcing the roots to c changes a PO under it, c is not allowed. Besides
//     random patterns, the PI assignments found by SAT are simulated too.
//  3. SAT for the remaining questions, asked for many leaf values at once:
//     "is there an x with U(x) in S (and roots forced to c observable)?".
//     A satisfying x settles the leaf value U(x), which is removed from S
//     before asking again; UNSAT settles all of S at once. If a set query
//     exceeds its conflict limit, the leaf values left in S are decided one
//     by one, where a hard one is specialized and proven by fraiging.
//
// Instead of building a miter network per cut, one solver holds the CNF of N
// (variable = object ID), which plays the role of copy C. For a cut, only the
// transitive fanout (TFO) of V is added again as copy C', together with mu;
// the rest of C' is shared with C. These clauses only define fresh variables,
// so they stay sound for later cuts, and learned clauses about N are reused.
// The set constraints of a query are guarded by an activation variable,
// which is fixed to false afterwards.

class FlexEngine {
 public:
  static const int kInitWords = 32;  // 2048 random patterns.
  static const int kMaxWords = 64;   // Up to 2048 more from SAT models.

  explicit FlexEngine(Abc_Ntk_t* pNtk)
      : pNtk_(pNtk), nObjs_(Abc_NtkObjNumMax(pNtk)), rank_(nObjs_, -1),
        inTfo_(nObjs_), rootIdx_(nObjs_, -1), copyVar_(nObjs_, -1) {
    Abc_Obj_t* pObj;
    int i;
    Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 1);  // Fanins before fanouts.
    Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
      rank_[Abc_ObjId(pObj)] = (int)topo_.size();
      topo_.push_back(pObj);
    }
    Vec_PtrFree(vNodes);
    for (int w = 0; w < kInitWords; ++w) AddSimWord({});
    BuildBaseSolver();
  }

  ~FlexEngine() {
    if (pSat_) sat_solver_delete(pSat_);
  }

  void Print(const KlCut& cut) {
    const int n = cut.U.size(), m = cut.V.size();
    const int nU = 1 << n, nC = 1 << m;
    const unsigned full = (1u << nC) - 1;
    FlushCounterexamples();
    for (int j = 0; j < m; ++j) rootIdx_[cut.V[j]] = j;
    CollectTfo(cut);

    // 1. Root values implied by each leaf value.
    std::vector<int> orig(nU, 0);
    for (int j = 0; j < m; ++j) {
      uint64_t tt = Lsv_CutTruth(Abc_NtkObj(pNtk_, cut.V[j]), cut.U);
      for (int u = 0; u < nU; ++u)
        if ((tt >> u) & 1) orig[u] |= 1 << (m - 1 - j);
    }

    // 2. Simulation.
    std::vector<uint64_t> match((size_t)nU * nWords_);
    std::vector<char> produced(nU, 0);
    for (int u = 0; u < nU; ++u) {
      for (int w = 0; w < nWords_; ++w) {
        uint64_t x = ~UINT64_C(0);
        for (int i = 0; i < n; ++i) {
          uint64_t leaf = Sim(cut.U[i], w);
          x &= ((u >> (n - 1 - i)) & 1) ? leaf : ~leaf;
        }
        match[(size_t)u * nWords_ + w] = x;
        if (x) produced[u] = 1;
      }
    }
    std::vector<unsigned> refuted(nU, 0);
    std::vector<uint64_t> diff(nWords_);
    for (int c = 0; c < nC; ++c) {
      SimulateForced(c, m, diff.data());
      for (int u = 0; u < nU; ++u) {
        if (!produced[u]) continue;
        for (int w = 0; w < nWords_; ++w)
          if (match[(size_t)u * nWords_ + w] & diff[w]) {
            refuted[u] |= 1u << c;
            break;
          }
      }
    }

    // 3. SAT. mask[u] holds the proven allowed values, todo[u] the values
    // still to be decided for a produced u.
    std::vector<unsigned> mask(nU, 0), todo(nU, 0);
    std::vector<char> unknown(nU, 0);  // Not yet known whether produced.
    bool needSat = false;
    for (int u = 0; u < nU; ++u) {
      if (produced[u]) {
        mask[u] = 1u << orig[u];
        todo[u] = full & ~refuted[u] & ~mask[u];
      } else {
        unknown[u] = 1;
      }
      if (unknown[u] || todo[u]) needSat = true;
    }
    if (needSat) {
      AddCopy(cut);
      auto becomesProduced = [&](int u) {
        mask[u] = 1u << orig[u];
        todo[u] = full & ~mask[u];
      };
      // Which of the unknown leaf values are produced?
      std::vector<char> set = unknown;
      bool proven = DecideSet(cut, set, -1, [&](int u) { becomesProduced(u); });
      for (int u = 0; u < nU; ++u) {
        if (!set[u]) continue;
        if (proven || Decide(cut, u, -1, orig[u]) == l_False)
          mask[u] = full;  // u is never produced.
        else
          becomesProduced(u);
      }
      // For each c, under which produced leaf values is it observable?
      for (int c = 0; c < nC; ++c) {
        std::vector<char> setC(nU, 0);
        bool any = false;
        for (int u = 0; u < nU; ++u)
          if ((todo[u] >> c) & 1) setC[u] = 1, any = true;
        if (!any) continue;
        bool provenC = DecideSet(cut, setC, c, [](int) {});
        for (int u = 0; u < nU; ++u) {
          if (!setC[u]) continue;
          // UNSAT: no PI assignment producing u notices roots forced to c.
          if (provenC || Decide(cut, u, c, orig[u]) == l_False)
            mask[u] |= 1u << c;
        }
      }
    }

    PrintIds(cut.V);
    printf(": ");
    PrintIds(cut.U);
    printf(":");
    for (int u = 0; u < nU; ++u) printf(" %X", mask[u]);
    printf("\n");
    for (int v : cut.V) rootIdx_[v] = -1;
  }

 private:
  // --- Simulation (word-major: word w of object id at w * nObjs_ + id) ---

  uint64_t Sim(int id, int w) const { return sim_[(size_t)w * nObjs_ + id]; }

  uint64_t NextRandom() {  // splitmix64
    uint64_t z = (rng_ += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
  }

  // Appends a word of 64 patterns: the given PI assignments (at most 64,
  // indexed by CI order) followed by random ones.
  void AddSimWord(const std::vector<std::vector<char>>& patterns) {
    const int w = nWords_++;
    sim_.resize((size_t)nWords_ * nObjs_);
    buf_.resize((size_t)nWords_ * nObjs_);
    uint64_t* s = &sim_[(size_t)w * nObjs_];
    s[Abc_ObjId(Abc_AigConst1(pNtk_))] = ~UINT64_C(0);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i) {
      uint64_t word = NextRandom();
      for (size_t b = 0; b < patterns.size(); ++b) {
        uint64_t bit = UINT64_C(1) << b;
        word = patterns[b][i] ? (word | bit) : (word & ~bit);
      }
      s[Abc_ObjId(pObj)] = word;
    }
    for (Abc_Obj_t* p : topo_) {
      uint64_t a = s[Abc_ObjFaninId0(p)], b = s[Abc_ObjFaninId1(p)];
      if (Abc_ObjFaninC0(p)) a = ~a;
      if (Abc_ObjFaninC1(p)) b = ~b;
      s[Abc_ObjId(p)] = a & b;
    }
  }

  // Simulates the PI assignments found by SAT since the last cut.
  void FlushCounterexamples() {
    size_t pos = 0;
    while (pos < cexes_.size() && nWords_ < kMaxWords) {
      size_t end = std::min(cexes_.size(), pos + 64);
      AddSimWord(std::vector<std::vector<char>>(cexes_.begin() + pos,
                                                cexes_.begin() + end));
      pos = end;
    }
    cexes_.clear();
  }

  void RecordCounterexample() {
    if (nWords_ >= kMaxWords) return;
    std::vector<char> x(Abc_NtkCiNum(pNtk_));
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i)
      x[i] = (char)sat_solver_var_value(pSat_, Abc_ObjId(pObj));
    cexes_.push_back(x);
  }

  // Collects the AND nodes in the TFO of V (except the roots) in topological
  // order and the COs driven by the TFO or by V.
  void CollectTfo(const KlCut& cut) {
    inTfo_.Next();
    tfo_.clear();
    cos_.clear();
    std::vector<Abc_Obj_t*> stack;
    for (int v : cut.V) {
      inTfo_.Set(v);
      stack.push_back(Abc_NtkObj(pNtk_, v));
    }
    while (!stack.empty()) {
      Abc_Obj_t *p = stack.back(), *pFanout;
      stack.pop_back();
      int j;
      Abc_ObjForEachFanout(p, pFanout, j) {
        if (inTfo_.TestAndSet(Abc_ObjId(pFanout))) continue;
        if (Abc_ObjIsCo(pFanout)) {
          cos_.push_back(pFanout);
        } else {
          tfo_.push_back(pFanout);
          stack.push_back(pFanout);
        }
      }
    }
    std::sort(tfo_.begin(), tfo_.end(), [this](Abc_Obj_t* a, Abc_Obj_t* b) {
      return rank_[Abc_ObjId(a)] < rank_[Abc_ObjId(b)];
    });
  }

  // diff[w]: patterns under which forcing the roots to c changes a PO.
  void SimulateForced(int c, int m, uint64_t* diff) {
    for (int w = 0; w < nWords_; ++w) {
      const uint64_t* s = &sim_[(size_t)w * nObjs_];
      uint64_t* f = &buf_[(size_t)w * nObjs_];
      // Values in N[V <- c].
      auto forced = [&](int id) -> uint64_t {
        int j = rootIdx_[id];
        if (j >= 0) return ((c >> (m - 1 - j)) & 1) ? ~UINT64_C(0) : 0;
        return inTfo_.Has(id) ? f[id] : s[id];
      };
      for (Abc_Obj_t* p : tfo_) {
        uint64_t a = forced(Abc_ObjFaninId0(p)), b = forced(Abc_ObjFaninId1(p));
        if (Abc_ObjFaninC0(p)) a = ~a;
        if (Abc_ObjFaninC1(p)) b = ~b;
        f[Abc_ObjId(p)] = a & b;
      }
      diff[w] = 0;
      for (Abc_Obj_t* pCo : cos_) {
        int d = Abc_ObjFaninId0(pCo);
        diff[w] |= s[d] ^ forced(d);
      }
    }
  }

  // --- SAT ---

  void AddClause(std::vector<int> lits) {
    sat_solver_addclause(pSat_, lits.data(), lits.data() + lits.size());
  }

  void AddAnd(int out, int a, int b) {
    AddClause({Abc_LitNot(out), a});
    AddClause({Abc_LitNot(out), b});
    AddClause({out, Abc_LitNot(a), Abc_LitNot(b)});
  }

  int NewVar() {
    int v = sat_solver_nvars(pSat_);
    sat_solver_setnvars(pSat_, v + 1);
    return v;
  }

  void BuildBaseSolver() {
    if (pSat_) sat_solver_delete(pSat_);
    pSat_ = sat_solver_new();
    sat_solver_setnvars(pSat_, nObjs_);
    AddClause({Abc_Var2Lit(Abc_ObjId(Abc_AigConst1(pNtk_)), 0)});
    for (Abc_Obj_t* p : topo_)
      AddAnd(Abc_Var2Lit(Abc_ObjId(p), 0),
             Abc_Var2Lit(Abc_ObjFaninId0(p), Abc_ObjFaninC0(p)),
             Abc_Var2Lit(Abc_ObjFaninId1(p), Abc_ObjFaninC1(p)));
  }

  // Literal of object id in copy C'.
  int CopyLit(int id, int fCompl) {
    int j = rootIdx_[id];
    int var = j >= 0 ? rootVar_[j] : inTfo_.Has(id) ? copyVar_[id] : id;
    return Abc_Var2Lit(var, fCompl);
  }

  // Adds copy C' of the TFO of V, with the roots replaced by new variables
  // p_j, and mu = OR over the affected POs of (Z XOR Z').
  void AddCopy(const KlCut& cut) {
    const int kMaxExtraVars = 4000000;  // Rebuild to bound the memory.
    if (sat_solver_nvars(pSat_) > nObjs_ + kMaxExtraVars) BuildBaseSolver();
    const int m = cut.V.size();
    int next = sat_solver_nvars(pSat_);
    sat_solver_setnvars(pSat_, next + m + (int)tfo_.size() +
                                   (int)cos_.size() + 1);
    rootVar_.assign(m, 0);
    for (int j = 0; j < m; ++j) rootVar_[j] = next++;
    for (Abc_Obj_t* p : tfo_) copyVar_[Abc_ObjId(p)] = next++;
    for (Abc_Obj_t* p : tfo_)
      AddAnd(Abc_Var2Lit(copyVar_[Abc_ObjId(p)], 0),
             CopyLit(Abc_ObjFaninId0(p), Abc_ObjFaninC0(p)),
             CopyLit(Abc_ObjFaninId1(p), Abc_ObjFaninC1(p)));
    muVar_ = next++;
    std::vector<int> big(1, Abc_Var2Lit(muVar_, 1));
    for (Abc_Obj_t* pCo : cos_) {
      // The output complement cancels in the XOR.
      int d = Abc_ObjFaninId0(pCo);
      int a = Abc_Var2Lit(d, 0), b = CopyLit(d, 0);
      int x = Abc_Var2Lit(next++, 0);
      AddClause({Abc_LitNot(x), a, b});
      AddClause({Abc_LitNot(x), Abc_LitNot(a), Abc_LitNot(b)});
      AddClause({x, Abc_LitNot(a), b});
      AddClause({x, a, Abc_LitNot(b)});
      AddClause({Abc_LitNot(x), Abc_Var2Lit(muVar_, 0)});
      big.push_back(x);
    }
    AddClause(big);  // mu -> some PO differs; mu = 0 if no PO is affected.
  }

  // Assumption literals U = u.
  static std::vector<int> LeafLits(const KlCut& cut, int u) {
    const int n = cut.U.size();
    std::vector<int> lits;
    for (int i = 0; i < n; ++i)  // u_1 (smallest ID) is the MSB.
      lits.push_back(Abc_Var2Lit(cut.U[i], !((u >> (n - 1 - i)) & 1)));
    return lits;
  }

  // Assumption literals p = c and mu = 1.
  void AppendForcedLits(std::vector<int>& lits, int c, int m) {
    for (int j = 0; j < m; ++j)
      lits.push_back(Abc_Var2Lit(rootVar_[j], !((c >> (m - 1 - j)) & 1)));
    lits.push_back(Abc_Var2Lit(muVar_, 0));
  }

  // Clause "t -> U != u".
  static std::vector<int> BlockLeafValue(const KlCut& cut, int u, int t) {
    const int n = cut.U.size();
    std::vector<int> lits(1, Abc_Var2Lit(t, 1));
    for (int i = 0; i < n; ++i)
      lits.push_back(Abc_Var2Lit(cut.U[i], (u >> (n - 1 - i)) & 1));
    return lits;
  }

  // Asks repeatedly for an x with U(x) in set (and, if c >= 0, with the
  // roots forced to c observable). Each found leaf value is removed from set
  // and passed to onFound. Returns true if no x exists for the rest of set,
  // false if the conflict limit was reached first.
  template <typename OnFound>
  bool DecideSet(const KlCut& cut, std::vector<char>& set, int c,
                 OnFound onFound) {
    const int kConfLimit = 20000;
    const int n = cut.U.size(), m = cut.V.size();
    bool any = false;
    for (int u = 0; u < (1 << n); ++u) any |= set[u] != 0;
    if (!any) return true;
    int t = NewVar();
    for (int u = 0; u < (1 << n); ++u)
      if (!set[u]) AddClause(BlockLeafValue(cut, u, t));
    std::vector<int> assumps(1, Abc_Var2Lit(t, 0));
    if (c >= 0) AppendForcedLits(assumps, c, m);
    bool proven = false;
    while (true) {
      int r = sat_solver_solve(pSat_, assumps.data(),
                               assumps.data() + assumps.size(), kConfLimit, 0,
                               0, 0);
      if (r == l_False) {
        proven = true;
        break;
      }
      if (r != l_True) break;
      int u = 0;
      for (int i = 0; i < n; ++i)
        u = (u << 1) | sat_solver_var_value(pSat_, cut.U[i]);
      assert(set[u]);
      RecordCounterexample();
      set[u] = 0;
      onFound(u);
      AddClause(BlockLeafValue(cut, u, t));
    }
    AddClause({Abc_Var2Lit(t, 1)});  // Retire the activation variable.
    return proven;
  }

  // Asks whether U = u can be produced (c < 0), or whether forcing the roots
  // to c can be observed under U = u. Easy questions are answered by the
  // shared solver; the rest go to a miter specialized to (u, c).
  int Decide(const KlCut& cut, int u, int c, int cOrig) {
    const int kConfLimit = 2000;
    std::vector<int> lits = LeafLits(cut, u);
    if (c >= 0) AppendForcedLits(lits, c, cut.V.size());
    int r = sat_solver_solve(pSat_, lits.data(), lits.data() + lits.size(),
                             kConfLimit, 0, 0, 0);
    if (r != l_Undef) return r;
    r = SolveCofactored(cut, u, c, cOrig);
    if (r != l_Undef) return r;
    return sat_solver_solve(pSat_, lits.data(), lits.data() + lits.size(), 0,
                            0, 0, 0);
  }

  // Builds a miter specialized to (u, c) and proves it by fraiging, as the
  // cec command of ABC does. Under U(x) = u, every node reading a leaf sees
  // the constant u_i, unless the leaf lies in the TFO of V (then its value
  // may change by forcing), and N(x) = N[V <- orig(u)](x). So copy A forces
  // the roots to c and copy B to orig(u), both with the leaves replaced by
  // constants; the rest is shared through structural hashing, and constant
  // propagation removes most of the difference logic. The output is
  // (U(x) = u) AND (some PO of A differs from B), or only the first part
  // if c < 0.
  int SolveCofactored(const KlCut& cut, int u, int c, int cOrig) {
    const int n = cut.U.size(), m = cut.V.size();
    Aig_Man_t* p = Aig_ManStart(3 * (int)topo_.size() + 16);
    std::vector<Aig_Obj_t*> base(nObjs_), a(nObjs_), b(nObjs_);
    Aig_Obj_t* pConst1 = Aig_ManConst1(p);
    int constId = Abc_ObjId(Abc_AigConst1(pNtk_));
    base[constId] = a[constId] = b[constId] = pConst1;
    auto leafConst = [&](int id) -> Aig_Obj_t* {
      if (c < 0 || inTfo_.Has(id)) return nullptr;
      for (int i = 0; i < n; ++i)
        if (cut.U[i] == id)
          return Aig_NotCond(pConst1, !((u >> (n - 1 - i)) & 1));
      return nullptr;
    };
    auto rootConst = [&](int value, int j) {
      return Aig_NotCond(pConst1, !((value >> (m - 1 - j)) & 1));
    };
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk_, pObj, i) {
      int id = Abc_ObjId(pObj);
      base[id] = a[id] = b[id] = Aig_ObjCreateCi(p);
      if (Aig_Obj_t* k = leafConst(id)) a[id] = b[id] = k;
    }
    for (Abc_Obj_t* pNode : topo_) {
      int id = Abc_ObjId(pNode);
      int f0 = Abc_ObjFaninId0(pNode), f1 = Abc_ObjFaninId1(pNode);
      int c0 = Abc_ObjFaninC0(pNode), c1 = Abc_ObjFaninC1(pNode);
      base[id] = Aig_And(p, Aig_NotCond(base[f0], c0),
                         Aig_NotCond(base[f1], c1));
      if (c < 0) continue;
      if (rootIdx_[id] >= 0) {
        a[id] = rootConst(c, rootIdx_[id]);
        b[id] = rootConst(cOrig, rootIdx_[id]);
      } else if (Aig_Obj_t* k = leafConst(id)) {
        a[id] = b[id] = k;
      } else {
        a[id] = Aig_And(p, Aig_NotCond(a[f0], c0), Aig_NotCond(a[f1], c1));
        b[id] = Aig_And(p, Aig_NotCond(b[f0], c0), Aig_NotCond(b[f1], c1));
      }
    }
    Aig_Obj_t* out = pConst1;
    for (int j = 0; j < n; ++j)
      out = Aig_And(p, out, Aig_NotCond(base[cut.U[j]],
                                        !((u >> (n - 1 - j)) & 1)));
    if (c >= 0) {
      Aig_Obj_t* diff = Aig_Not(pConst1);
      for (Abc_Obj_t* pCo : cos_) {
        int d = Abc_ObjFaninId0(pCo);
        diff = Aig_Or(p, diff, Aig_Exor(p, a[d], b[d]));
      }
      out = Aig_And(p, out, diff);
    }
    Aig_ObjCreateCo(p, out);
    Aig_ManCleanup(p);
    int r = Fra_FraigCec(&p, 100000, 0);  // 1: UNSAT, 0: SAT, -1: unknown.
    Aig_ManStop(p);
    return r == 1 ? l_False : r == 0 ? l_True : l_Undef;
  }

  Abc_Ntk_t* pNtk_;
  int nObjs_;
  std::vector<Abc_Obj_t*> topo_;
  std::vector<int> rank_;
  int nWords_ = 0;
  std::vector<uint64_t> sim_, buf_;
  uint64_t rng_ = UINT64_C(0x5EED5EED12345678);
  std::vector<std::vector<char>> cexes_;  // PI assignments found by SAT.
  Marks inTfo_;
  std::vector<int> rootIdx_, copyVar_, rootVar_;
  std::vector<Abc_Obj_t*> tfo_, cos_;
  sat_solver* pSat_ = nullptr;
  int muVar_ = -1;
};

}  // namespace

int Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  // Enumerate first: the flexibility engine overwrites traversal IDs.
  std::vector<KlCut> maxCuts = KlEnumerator(pNtk, k, l).Run();
  if (maxCuts.empty()) return 0;
  FlexEngine engine(pNtk);
  for (const KlCut& cut : maxCuts) engine.Print(cut);
  return 0;
}
