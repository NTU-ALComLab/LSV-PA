// LSV PA2: lsv_kl_flex <k> <l>
//
// Enumerates the maximum KL cuts (U, V) of a strashed AIG and prints the
// flexibility of each of them.
//
// Step 1 (enumeration).  A KL cut is described by its "region" R = V + I(U, V)
// (the roots and the interior nodes):
//   * U is exactly the set of fanins of R that are not in R,
//   * every node of R that has a fanout outside R (or drives a PO) is a root.
// So a region R fixes U and the set Vmin of nodes that are forced to be roots,
// and the KL cuts with this region are (U, V) for Vmin <= V <= R.  The size of
// all of them is |R|, hence it is enough to find the regions of maximum size.
//
// A region is a union of connected regions ("pieces") that do not touch each
// other.  The pieces are enumerated from the k-feasible cuts of PA1: the cone
// of a node w.r.t. one of its cuts is a seed, and a seed is extended by
// deciding, for every fanout of a node in the region, whether this fanout is
// inside the region (then the cut of its other fanin is chosen among the
// k-feasible cuts) or outside (then the node becomes a root).  Finally pieces
// are combined by a branch-and-bound search.
//
// Step 2 (flexibility).  A pair (u, c) is not in the flexibility iff some
// input produces the leaf value u and a PO changes when the roots are replaced
// by the constants c.  Most of these pairs are found by simulating random
// patterns; the others are decided by a SAT solver on a miter of the network
// and of a copy whose roots are replaced by free variables.

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace std;

namespace {

typedef vector<int> IdVec;

// A k-feasible cut (own data structure, as in PA1): sorted leaf IDs plus a
// 64-bit signature that is used to skip hopeless merges and subset tests.
enum { KL_KMAX = 7 };
struct Cut {
  uint64_t sig;
  int n;
  int v[KL_KMAX];
};

inline int CountOnes64(uint64_t x) {
  int c = 0;
  for (; x; x &= x - 1) c++;
  return c;
}

// returns true iff the leaves of a are a subset of the leaves of b
inline bool CutIsSubset(const Cut& a, const Cut& b) {
  if (a.n > b.n || (a.sig & ~b.sig)) return false;
  int j = 0;
  for (int i = 0; i < a.n; i++) {
    while (j < b.n && b.v[j] < a.v[i]) j++;
    if (j == b.n || b.v[j] != a.v[i]) return false;
    j++;
  }
  return true;
}

class KlMan {
 public:
  KlMan(Abc_Ntk_t* pNtk, int k, int l) : pNtk_(pNtk), k_(k), l_(l) {}
  void Run();

 private:
  // ---- network -------------------------------------------------------------
  enum { KIND_OTHER = 0, KIND_CI = 1, KIND_AND = 2 };
  Abc_Ntk_t* pNtk_;
  int k_, l_;
  int nObj_ = 0;
  vector<unsigned char> kind_;      // KIND_*
  vector<int> fi0_, fi1_;           // fanin IDs of AND nodes
  vector<unsigned char> fc0_, fc1_; // fanin complement flags
  vector<IdVec> fanouts_;           // AND fanouts of every object
  vector<unsigned char> drivesCo_;  // the object drives a CO
  vector<int> rank_;                // position of an AND node in topological order
  vector<int> minDepth_;            // length of the shortest path to a CI
  IdVec order_;                     // AND nodes in topological order
  vector<vector<Cut> > cuts_;       // irredundant k-feasible cuts of every object (trivial cut first)

  void BuildGraph();
  void EnumerateCuts();

  // ---- shared scratch data --------------------------------------------------
  int stamp_ = 0;
  vector<int> visit_, cutMark_;
  IdVec stk_, stk2_, newNodes_;
  vector<int> leafCnt_;             // > 0 iff the object is a leaf of the current region

  bool LeafHasFreePath(int u);

  // ---- enumeration of the connected pieces ----------------------------------
  enum { ST_NONE = 0, ST_R = 1, ST_U = 2, ST_OUT = 3 };
  enum { OP_ADD_R, OP_ADD_U, OP_OUT, OP_ROOT, OP_COVER };
  struct Undo {
    unsigned char op, old;
    int id;
  };
  vector<unsigned char> status_;    // ST_*
  vector<unsigned char> isRoot_;    // declared root
  vector<unsigned char> covered_;   // in the cone of a declared root
  IdVec Rlist_, Ulist_;
  int nRoots_ = 0, nUncovered_ = 0, topRank_ = 0;
  vector<Undo> undo_;

  struct Piece {
    size_t off;                     // pool_: R nodes, then leaves, then roots
    int nR, nU, nV;
  };
  vector<Piece> pieces_;
  vector<int> pool_;
  int L_ = 1;                       // root budget of the current stage (1, 2, ..., l)
  int inc_ = 0;                     // lower bound on the maximum size of the current stage
  int B_[8] = {0};                  // B_[j]: maximum size of a KL cut with at most j roots

  void UndoTo(size_t mark);
  bool PushR(int id);
  bool PushU(int id);
  void Cover(int x);
  bool DeclareRoot(int x);
  // With all roots used the region cannot grow any more: it is useless if a
  // node is not in the cone of a root or if the region is too small.
  bool Dead() const { return nRoots_ == L_ && (nUncovered_ > 0 || (int)Rlist_.size() < inc_); }
  bool DomOk() { return (int)Ulist_.size() < k_ || DomSize() >= inc_; }
  int DomSize();
  bool AddCone(int g, const Cut& cut, bool& fLeavesAdded);
  bool CheckLeaves();
  void Grow(size_t ri, size_t fi);
  void RecordPiece();
  void EnumeratePieces();

  // ---- combination of the pieces --------------------------------------------
  vector<int> sorted_;              // piece indices, largest first
  vector<unsigned char> inR_;
  IdVec unionU_, chosen_;
  int best_ = 0;
  vector<IdVec> results_;

  void Combine(int start, int curSize, int q);

  // ---- flexibility ------------------------------------------------------------
  enum { SIM_WORDS = 32 };
  vector<int> tfoMark_, rootIdx_;
  vector<int> varX_, varY_, varD_;  // SAT variables of copy C, of copy C' and of the differences
  IdVec nodesP_, drivers_;          // nodes of copy C' in topological order; drivers of the POs that can differ
  int tfoStamp_ = 0;                // tfoMark_[x] == tfoStamp_: x is in the fanout of the roots
  vector<uint64_t> sim_, simY_;     // random simulation of the network and of copy C'
  sat_solver* pSat_ = NULL;         // contains the CNF of the network (copy C)
  int nBaseVars_ = 0;

  void PrepareFlex();
  void SimulateCopy(int c, int m);
  bool SolvePair(vector<lit>& assump, int nBase, const IdVec& U, int uv, int c, int m, int varMu, int& nVars);

  void EmitRegion(const IdVec& combo);
  void EmitRec(const IdVec& U, const IdVec& Vmin, const vector<unsigned>& masksMin, const IdVec& extra, size_t pos, IdVec& picked);
  void ComputeFlex(const IdVec& U, const IdVec& V, vector<unsigned>& masks);
  void PrintCut(const IdVec& U, const IdVec& V, const IdVec& Vmin, const vector<unsigned>& masksMin);
};

// -----------------------------------------------------------------------------
// network
// -----------------------------------------------------------------------------

void KlMan::BuildGraph() {
  Abc_Obj_t* pObj;
  int i;
  nObj_ = Abc_NtkObjNumMax(pNtk_);
  kind_.assign(nObj_, KIND_OTHER);
  fi0_.assign(nObj_, -1);
  fi1_.assign(nObj_, -1);
  fc0_.assign(nObj_, 0);
  fc1_.assign(nObj_, 0);
  fanouts_.assign(nObj_, IdVec());
  drivesCo_.assign(nObj_, 0);
  rank_.assign(nObj_, -1);
  minDepth_.assign(nObj_, 0);
  Abc_NtkForEachCi(pNtk_, pObj, i) kind_[Abc_ObjId(pObj)] = KIND_CI;
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk_, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    int id = Abc_ObjId(pObj);
    kind_[id] = KIND_AND;
    fi0_[id] = Abc_ObjFaninId0(pObj);
    fi1_[id] = Abc_ObjFaninId1(pObj);
    fc0_[id] = Abc_ObjFaninC0(pObj);
    fc1_[id] = Abc_ObjFaninC1(pObj);
    rank_[id] = (int)order_.size();
    order_.push_back(id);
    minDepth_[id] = 1 + min(minDepth_[fi0_[id]], minDepth_[fi1_[id]]);
    fanouts_[fi0_[id]].push_back(id);
    fanouts_[fi1_[id]].push_back(id);
  }
  Vec_PtrFree(vNodes);
  Abc_NtkForEachCo(pNtk_, pObj, i) drivesCo_[Abc_ObjFaninId0(pObj)] = 1;

  visit_.assign(nObj_, 0);
  cutMark_.assign(nObj_, 0);
  leafCnt_.assign(nObj_, 0);
  status_.assign(nObj_, ST_NONE);
  isRoot_.assign(nObj_, 0);
  covered_.assign(nObj_, 0);
  inR_.assign(nObj_, 0);
  tfoMark_.assign(nObj_, 0);
  rootIdx_.assign(nObj_, -1);
  varX_.assign(nObj_, -1);
  varY_.assign(nObj_, -1);
  varD_.assign(nObj_, -1);
}

// The k-feasible cuts of PA1: the cuts of a node are its trivial cut and the
// unions (of at most k leaves) of one cut of each fanin.  Only irredundant
// cuts are kept (a cut that contains another cut of the same node has a leaf
// that is not needed, so it can never satisfy (K3)).
void KlMan::EnumerateCuts() {
  cuts_.assign(nObj_, vector<Cut>());
  Cut t;
  for (int id = 0; id < nObj_; id++)
    if (kind_[id] == KIND_CI) {
      t.sig = (uint64_t)1 << (id & 63);
      t.n = 1;
      t.v[0] = id;
      cuts_[id].push_back(t);
    }
  vector<Cut> res;
  for (int id : order_) {
    const vector<Cut>& c0 = cuts_[fi0_[id]];
    const vector<Cut>& c1 = cuts_[fi1_[id]];
    res.clear();
    for (const Cut& a : c0)
      for (const Cut& b : c1) {
        t.sig = a.sig | b.sig;
        if (CountOnes64(t.sig) > k_) continue;
        // merge the two sorted leaf lists
        int i = 0, j = 0, n = 0;
        bool fOk = true;
        while (i < a.n || j < b.n) {
          if (n == k_) {
            fOk = false;
            break;
          }
          if (j == b.n || (i < a.n && a.v[i] < b.v[j])) t.v[n++] = a.v[i++];
          else if (i == a.n || b.v[j] < a.v[i]) t.v[n++] = b.v[j++];
          else {
            t.v[n++] = a.v[i++];
            j++;
          }
        }
        if (!fOk) continue;
        t.n = n;
        // skip the cut if it contains (or equals) a cut found before
        bool fDominated = false;
        for (const Cut& r : res)
          if (CutIsSubset(r, t)) {
            fDominated = true;
            break;
          }
        if (fDominated) continue;
        // remove the cuts that contain the new cut
        size_t w = 0;
        for (size_t q = 0; q < res.size(); q++)
          if (!CutIsSubset(t, res[q])) {
            if (w != q) res[w] = res[q];
            w++;
          }
        res.resize(w);
        res.push_back(t);
      }
    vector<Cut>& out = cuts_[id];
    out.reserve(res.size() + 1);
    t.sig = (uint64_t)1 << (id & 63);
    t.n = 1;
    t.v[0] = id;
    out.push_back(t);
    out.insert(out.end(), res.begin(), res.end());
  }
}

// Second half of (K3): leaf u has a path to a CI that avoids the other leaves.
bool KlMan::LeafHasFreePath(int u) {
  int s = ++stamp_;
  stk2_.clear();
  stk2_.push_back(u);
  visit_[u] = s;
  while (!stk2_.empty()) {
    int n = stk2_.back();
    stk2_.pop_back();
    if (kind_[n] == KIND_CI) return true;
    if (kind_[n] != KIND_AND) continue;
    int a = fi0_[n], b = fi1_[n];
    if (minDepth_[a] < minDepth_[b]) swap(a, b);  // expand the shallower fanin first
    if (visit_[a] != s && leafCnt_[a] == 0) {
      visit_[a] = s;
      stk2_.push_back(a);
    }
    if (visit_[b] != s && leafCnt_[b] == 0) {
      visit_[b] = s;
      stk2_.push_back(b);
    }
  }
  return false;
}

// -----------------------------------------------------------------------------
// enumeration of the connected pieces
// -----------------------------------------------------------------------------

void KlMan::UndoTo(size_t mark) {
  while (undo_.size() > mark) {
    Undo e = undo_.back();
    undo_.pop_back();
    switch (e.op) {
      case OP_ADD_R:
        Rlist_.pop_back();
        status_[e.id] = e.old;
        nUncovered_--;
        break;
      case OP_ADD_U:
        Ulist_.pop_back();
        status_[e.id] = e.old;
        leafCnt_[e.id]--;
        break;
      case OP_OUT:
        status_[e.id] = ST_NONE;
        break;
      case OP_ROOT:
        isRoot_[e.id] = 0;
        nRoots_--;
        break;
      case OP_COVER:
        covered_[e.id] = 0;
        nUncovered_++;
        break;
    }
  }
}

// Makes a node a leaf.  Region nodes that feed a leaf must be roots.
bool KlMan::PushU(int id) {
  Undo e = {OP_ADD_U, status_[id], id};
  undo_.push_back(e);
  status_[id] = ST_U;
  leafCnt_[id]++;
  Ulist_.push_back(id);
  if (kind_[id] == KIND_AND)
    for (int j = 0; j < 2; j++) {
      int f = j ? fi1_[id] : fi0_[id];
      if (status_[f] == ST_R && !isRoot_[f] && !DeclareRoot(f)) return false;
    }
  return true;
}

// Number of nodes that can still belong to a region whose leaves are exactly
// the current leaves: the nodes all of whose paths to the PIs pass through a
// leaf (computed from the leaves towards the POs), except excluded nodes.
// The count stops as soon as it reaches the bound inc_.
int KlMan::DomSize() {
  int s = ++stamp_, cnt = 0;
  stk2_.clear();
  for (int u : Ulist_) {
    visit_[u] = s;
    stk2_.push_back(u);
  }
  while (!stk2_.empty()) {
    int z = stk2_.back();
    stk2_.pop_back();
    for (int y : fanouts_[z])
      if (visit_[y] != s && status_[y] != ST_OUT && visit_[fi0_[y]] == s && visit_[fi1_[y]] == s) {
        visit_[y] = s;
        if (++cnt >= inc_) return cnt;
        stk2_.push_back(y);
      }
  }
  return cnt;
}

// Marks x and the region nodes in its fanin cone as covered by a root.
void KlMan::Cover(int x) {
  if (covered_[x]) return;
  stk2_.clear();
  stk2_.push_back(x);
  covered_[x] = 1;
  nUncovered_--;
  Undo c = {OP_COVER, 0, x};
  undo_.push_back(c);
  while (!stk2_.empty()) {
    int n = stk2_.back();
    stk2_.pop_back();
    for (int j = 0; j < 2; j++) {
      int f = j ? fi1_[n] : fi0_[n];
      if (status_[f] != ST_R || covered_[f]) continue;
      covered_[f] = 1;
      nUncovered_--;
      Undo cf = {OP_COVER, 0, f};
      undo_.push_back(cf);
      stk2_.push_back(f);
    }
  }
}

// Declares x a root.
bool KlMan::DeclareRoot(int x) {
  if (nRoots_ >= L_) return false;
  Undo e = {OP_ROOT, 0, x};
  undo_.push_back(e);
  isRoot_[x] = 1;
  nRoots_++;
  Cover(x);
  return true;
}

// Adds a node to the region.  A node that drives a PO (or has no fanout at
// all) cannot be an interior node, so it is declared a root immediately.
bool KlMan::PushR(int id) {
  Undo e = {OP_ADD_R, status_[id], id};
  undo_.push_back(e);
  status_[id] = ST_R;
  covered_[id] = 0;
  nUncovered_++;
  Rlist_.push_back(id);
  bool fRoot = drivesCo_[id] || fanouts_[id].empty();
  bool fCover = false;
  for (int y : fanouts_[id]) {
    unsigned char st = status_[y];
    if (st == ST_R) {
      if (covered_[y]) fCover = true;
    } else if (st != ST_NONE || rank_[y] > topRank_) {
      fRoot = true;  // a fanout that is certainly outside the region
    }
  }
  if (fCover) Cover(id);
  if (fRoot) return DeclareRoot(id);
  return true;
}

// Makes the cone of g w.r.t. the given cut of g part of the region: the cut
// nodes become leaves and the nodes between g and the cut join the region.
// Fails if this is inconsistent with the current region, i.e., if the leaves
// that g reaches (stopping at the leaves of the extended region) are not
// exactly the given cut.  On failure the caller has to undo.
bool KlMan::AddCone(int g, const Cut& cut, bool& fLeavesAdded) {
  int nNew = 0;
  for (int i = 0; i < cut.n; i++) {
    int c = cut.v[i];
    if (status_[c] == ST_R) return false;
    if (status_[c] != ST_U) nNew++;
  }
  if ((int)Ulist_.size() + nNew > k_) return false;
  if (cut.n == 1 && cut.v[0] == g) {  // trivial cut: g itself is a leaf
    if (status_[g] != ST_U) {
      fLeavesAdded = true;
      return PushU(g);
    }
    return true;
  }
  int s = ++stamp_;
  for (int i = 0; i < cut.n; i++) cutMark_[cut.v[i]] = s;
  newNodes_.clear();
  stk_.clear();
  stk_.push_back(g);
  visit_[g] = s;
  int nReached = 0;
  while (!stk_.empty()) {
    int n = stk_.back();
    stk_.pop_back();
    if (cutMark_[n] == s) {
      nReached++;
      continue;
    }
    if (kind_[n] != KIND_AND || status_[n] == ST_U || status_[n] == ST_OUT) return false;
    if (status_[n] == ST_NONE) newNodes_.push_back(n);
    for (int j = 0; j < 2; j++) {
      int f = j ? fi1_[n] : fi0_[n];
      if (visit_[f] != s) {
        visit_[f] = s;
        stk_.push_back(f);
      }
    }
  }
  if (nReached != cut.n) return false;  // a cut node is not reached
  for (int i = 0; i < cut.n; i++)
    if (status_[cut.v[i]] != ST_U) {
      fLeavesAdded = true;
      if (!PushU(cut.v[i])) return false;
    }
  for (int n : newNodes_)
    if (!PushR(n)) return false;
  return true;
}

bool KlMan::CheckLeaves() {
  for (int u : Ulist_)
    if (!LeafHasFreePath(u)) return false;
  return true;
}

void KlMan::RecordPiece() {
  int size = (int)Rlist_.size();
  // the other pieces of a region have at most B_[L_ - nRoots_] nodes
  if (size + B_[L_ - nRoots_] < inc_) return;
  if (size > inc_) inc_ = size;
  Piece p;
  p.off = pool_.size();
  p.nR = size;
  p.nU = (int)Ulist_.size();
  p.nV = nRoots_;
  for (int r : Rlist_) pool_.push_back(r);
  for (int u : Ulist_) pool_.push_back(u);
  for (int r : Rlist_)
    if (isRoot_[r]) pool_.push_back(r);
  pieces_.push_back(p);
}

// Decides the fanouts of the region nodes, starting at fanout fi of the ri-th
// region node.  Every fanout y of a region node x is either inside the final
// region or outside; in the latter case x must be a root.
void KlMan::Grow(size_t ri, size_t fi) {
  size_t mark = undo_.size();
  while (true) {
    // find the next undecided fanout
    bool fFound = false, fDead = false;
    int x = -1, y = -1;
    while (ri < Rlist_.size()) {
      x = Rlist_[ri];
      const IdVec& fo = fanouts_[x];
      while (fi < fo.size()) {
        y = fo[fi];
        unsigned char st = status_[y];
        if (st == ST_R) {
          fi++;
          continue;
        }
        if (st != ST_NONE || rank_[y] > topRank_) {  // y is certainly outside
          if (!isRoot_[x] && (!DeclareRoot(x) || Dead())) {
            fDead = true;
            break;
          }
          fi++;
          continue;
        }
        fFound = true;
        break;
      }
      if (fFound || fDead) break;
      ri++;
      fi = 0;
    }
    if (fDead) break;
    if (!fFound) {
      RecordPiece();
      break;
    }
    // case 1: y is inside the region (y then needs another root above it)
    if (nRoots_ < L_) {
      int g = (fi0_[y] == x) ? fi1_[y] : fi0_[y];
      if (status_[g] == ST_R || status_[g] == ST_U) {
        size_t m2 = undo_.size();
        if (PushR(y) && !Dead()) Grow(ri, fi);
        UndoTo(m2);
      } else {
        const vector<Cut>& cg = cuts_[g];
        size_t nTry = (status_[g] == ST_OUT) ? 1 : cg.size();  // an outside node can only be a leaf
        for (size_t ci = 0; ci < nTry; ci++) {
          size_t m2 = undo_.size();
          bool fLeavesAdded = false;
          if (AddCone(g, cg[ci], fLeavesAdded) && PushR(y) && !Dead() &&
              (!fLeavesAdded || (CheckLeaves() && DomOk())))
            Grow(ri, fi);
          UndoTo(m2);
        }
      }
    }
    // case 2: y is outside the region, so x is a root
    Undo e = {OP_OUT, 0, y};
    undo_.push_back(e);
    status_[y] = ST_OUT;
    if (!isRoot_[x] && (!DeclareRoot(x) || Dead())) break;
    {  // the other fanin of y also has a fanout outside the region
      int g = (fi0_[y] == x) ? fi1_[y] : fi0_[y];
      if (status_[g] == ST_R && !isRoot_[g] && (!DeclareRoot(g) || Dead())) break;
    }
    fi++;
  }
  UndoTo(mark);
}

void KlMan::EnumeratePieces() {
  for (int t : order_) {
    topRank_ = rank_[t];  // t is the last node of the piece in topological order
    const vector<Cut>& ct = cuts_[t];
    for (size_t ci = 1; ci < ct.size(); ci++) {
      bool fLeavesAdded = false;
      if (AddCone(t, ct[ci], fLeavesAdded) && (isRoot_[t] || DeclareRoot(t)) && !Dead() &&
          CheckLeaves() && DomOk())
        Grow(0, 0);
      UndoTo(0);
    }
  }
}

// -----------------------------------------------------------------------------
// combination of the pieces
// -----------------------------------------------------------------------------

// Adds pieces sorted_[start..] to the current region.  Pieces of one region
// must not overlap or touch each other.  q is the number of roots left.
void KlMan::Combine(int start, int curSize, int q) {
  int nPieces = (int)sorted_.size();
  for (int j = start; j < nPieces; j++) {
    const Piece& p = pieces_[sorted_[j]];
    // every further piece is not larger than p and needs at least one root
    if ((long long)curSize + (long long)p.nR * q < best_) break;
    if (p.nV > q) continue;
    if (curSize + p.nR + B_[q - p.nV] < best_) continue;
    const int* pR = &pool_[p.off];
    const int* pU = pR + p.nR;
    int nNew = 0;
    bool fOk = true;
    for (int i = 0; i < p.nU && fOk; i++) {
      if (inR_[pU[i]]) fOk = false;
      else if (leafCnt_[pU[i]] == 0) nNew++;
    }
    if (!fOk || (int)unionU_.size() + nNew > k_) continue;
    for (int i = 0; i < p.nR && fOk; i++)
      if (inR_[pR[i]] || leafCnt_[pR[i]] > 0) fOk = false;
    if (!fOk) continue;
    for (int i = 0; i < p.nR; i++) inR_[pR[i]] = 1;
    for (int i = 0; i < p.nU; i++)
      if (leafCnt_[pU[i]]++ == 0) unionU_.push_back(pU[i]);
    if (nNew > 0 && !chosen_.empty())  // (K3) for the union of the leaves
      for (size_t i = 0; i < unionU_.size() && fOk; i++)
        if (!LeafHasFreePath(unionU_[i])) fOk = false;
    if (fOk) {
      int total = curSize + p.nR;
      chosen_.push_back(sorted_[j]);
      if (total > best_) {
        best_ = total;
        results_.clear();
      }
      if (total == best_) results_.push_back(chosen_);
      if (q - p.nV > 0) Combine(j + 1, total, q - p.nV);
      chosen_.pop_back();
    }
    for (int i = p.nU - 1; i >= 0; i--)
      if (--leafCnt_[pU[i]] == 0) unionU_.pop_back();
    for (int i = 0; i < p.nR; i++) inR_[pR[i]] = 0;
  }
}

// -----------------------------------------------------------------------------
// flexibility
// -----------------------------------------------------------------------------

// Data shared by the flexibility computations of all cuts: a bit-parallel
// random simulation of the network and a SAT solver with the CNF of the
// network (copy C).  The solver is bookmarked here, and every cut rolls it
// back to this state when it is done.
void KlMan::PrepareFlex() {
  sim_.assign((size_t)nObj_ * SIM_WORDS, 0);
  simY_.assign((size_t)nObj_ * SIM_WORDS, 0);
  uint64_t seed = 0x9E3779B97F4A7C15ull;
  nBaseVars_ = 0;
  for (int id = 0; id < nObj_; id++)
    if (kind_[id] == KIND_CI) {
      varX_[id] = nBaseVars_++;
      uint64_t* p = &sim_[(size_t)id * SIM_WORDS];
      for (int w = 0; w < SIM_WORDS; w++) {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        p[w] = seed;
      }
    }
  for (int x : order_) {
    varX_[x] = nBaseVars_++;
    uint64_t* p = &sim_[(size_t)x * SIM_WORDS];
    const uint64_t* a = &sim_[(size_t)fi0_[x] * SIM_WORDS];
    const uint64_t* b = &sim_[(size_t)fi1_[x] * SIM_WORDS];
    uint64_t ma = fc0_[x] ? ~(uint64_t)0 : 0, mb = fc1_[x] ? ~(uint64_t)0 : 0;
    for (int w = 0; w < SIM_WORDS; w++) p[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
  pSat_ = sat_solver_new();
  sat_solver_setnvars(pSat_, nBaseVars_);
  lit cl[3];
  for (int x : order_) {
    lit lx = toLitCond(varX_[x], 0);
    lit la = toLitCond(varX_[fi0_[x]], fc0_[x]);
    lit lb = toLitCond(varX_[fi1_[x]], fc1_[x]);
    cl[0] = lit_neg(lx), cl[1] = la;
    sat_solver_addclause(pSat_, cl, cl + 2);
    cl[0] = lit_neg(lx), cl[1] = lb;
    sat_solver_addclause(pSat_, cl, cl + 2);
    cl[0] = lx, cl[1] = lit_neg(la), cl[2] = lit_neg(lb);
    sat_solver_addclause(pSat_, cl, cl + 3);
  }
  sat_solver_bookmark(pSat_);
}

// Simulates copy C' on the random patterns with the roots forced to the value c.
void KlMan::SimulateCopy(int c, int m) {
  for (int x : nodesP_) {
    uint64_t* y = &simY_[(size_t)x * SIM_WORDS];
    if (rootIdx_[x] >= 0) {  // the root with the smallest ID is the MSB
      uint64_t val = ((c >> (m - 1 - rootIdx_[x])) & 1) ? ~(uint64_t)0 : 0;
      for (int w = 0; w < SIM_WORDS; w++) y[w] = val;
      continue;
    }
    int f0 = fi0_[x], f1 = fi1_[x];
    const uint64_t* a = (tfoMark_[f0] == tfoStamp_) ? &simY_[(size_t)f0 * SIM_WORDS] : &sim_[(size_t)f0 * SIM_WORDS];
    const uint64_t* b = (tfoMark_[f1] == tfoStamp_) ? &simY_[(size_t)f1 * SIM_WORDS] : &sim_[(size_t)f1 * SIM_WORDS];
    uint64_t ma = fc0_[x] ? ~(uint64_t)0 : 0, mb = fc1_[x] ? ~(uint64_t)0 : 0;
    for (int w = 0; w < SIM_WORDS; w++) y[w] = (a[w] ^ ma) & (b[w] ^ mb);
  }
}

// Decides by SAT whether the pair (u, c) is bad.  The first nBase entries of
// assump are the assumptions U = u, (roots in C) = c* and p = c.
// A plain call (with mu assumed) is tried first.  If it does not finish within
// a few conflicts, the difference is followed from the roots towards the POs:
// for every node of C' (in topological order) that never differs from its copy
// in the patterns with U = u, a bounded call tries to prove that it cannot
// differ at all.  What is proven is added as a clause guarded by a new
// activation variable; these lemmas cut the difference off where it dies out,
// which makes the final call (with mu assumed again) easy.  The final call is
// attempted with a small budget from time to time, because usually only a few
// of the lemmas are needed, and the nodes that stay undecided are retried
// with larger budgets until the pair is decided.
bool KlMan::SolvePair(vector<lit>& assump, int nBase, const IdVec& U, int uv, int c, int m, int varMu, int& nVars) {
  const int CONF_FIRST = 1000;  // conflict budget of the plain call
  const int CONF_NODE = 300;    // ... of one node in the first round
  const int CONF_TRY = 2000;    // ... of an early attempt of the final call
  int n = (int)U.size();
  lit lMu = toLitCond(varMu, 0);
  assump.resize(nBase + 1);
  assump[nBase] = lMu;
  int st = sat_solver_solve(pSat_, assump.data(), assump.data() + assump.size(), CONF_FIRST, 0, 0, 0);
  if (st != l_Undef) return st == l_True;

  // the nodes that do not differ in any pattern with U = u
  SimulateCopy(c, m);
  uint64_t maskU[SIM_WORDS];
  for (int w = 0; w < SIM_WORDS; w++) {
    maskU[w] = ~(uint64_t)0;
    for (int j = 0; j < n; j++) {
      uint64_t val = sim_[(size_t)U[j] * SIM_WORDS + w];
      maskU[w] &= ((uv >> (n - 1 - j)) & 1) ? val : ~val;
    }
  }
  IdVec cand;
  for (int x : nodesP_) {
    if (rootIdx_[x] >= 0) continue;
    const uint64_t* a = &sim_[(size_t)x * SIM_WORDS];
    const uint64_t* b = &simY_[(size_t)x * SIM_WORDS];
    bool fDiff = false;
    for (int w = 0; w < SIM_WORDS && !fDiff; w++) fDiff = ((a[w] ^ b[w]) & maskU[w]) != 0;
    if (!fDiff) cand.push_back(x);
  }
  sat_solver_setnvars(pSat_, nVars + 1);
  lit lAct = toLitCond(nVars++, 0);
  assump.resize(nBase + 2);
  assump[nBase] = lAct;
  lit cl[2];
  for (ABC_INT64_T budget = CONF_NODE;; budget *= 4) {
    size_t nLeft = 0, nextTry = 16;
    for (size_t i = 0; i < cand.size(); i++) {
      int x = cand[i];
      bool fTry = false;
      assump[nBase + 1] = toLitCond(varD_[x], 0);
      st = sat_solver_solve(pSat_, assump.data(), assump.data() + assump.size(), budget, 0, 0, 0);
      if (st == l_False) {  // the node never differs
        cl[0] = lit_neg(lAct), cl[1] = toLitCond(varD_[x], 1);
        sat_solver_addclause(pSat_, cl, cl + 2);
      } else if (st == l_True) {  // it can differ; if a PO differs as well, the pair is bad
        for (int d : drivers_)
          if (sat_solver_var_value(pSat_, varD_[d])) return true;
      } else {
        cand[nLeft++] = x;
        fTry = (nLeft % 4 == 1);
      }
      if (i + 1 == nextTry) fTry = true, nextTry *= 2;
      if (fTry) {
        assump[nBase + 1] = lMu;
        st = sat_solver_solve(pSat_, assump.data(), assump.data() + assump.size(), CONF_TRY, 0, 0, 0);
        if (st != l_Undef) return st == l_True;
      }
    }
    cand.resize(nLeft);
    assump[nBase + 1] = lMu;
    st = sat_solver_solve(pSat_, assump.data(), assump.data() + assump.size(), cand.empty() ? 0 : budget * 16, 0, 0, 0);
    if (st != l_Undef) return st == l_True;
  }
}

// Flexibility of the KL cut (U, V).  A pair (u, c) is "bad" (not in the
// flexibility) iff some input x has U(x) = u and a PO that changes when every
// fanout of root v_j reads the constant c_j instead of v_j.
//
// Copy C' of the network consists of the nodes in the transitive fanout of the
// roots (that reach a PO); the roots themselves are replaced by the constants
// (simulation) or by free variables p_j (SAT).
//   1. The random patterns are simulated on C' for every root value c; each
//      pattern with a changed PO gives a bad pair.
//   2. SAT decides the remaining pairs.  Every node of C' has a variable d
//      with d <-> (the node differs from its copy in C) and d -> (the d of
//      some fanin), and mu -> (the d of some PO).  The pair (u, c) is bad iff the
//      formula is satisfiable under the assumptions U = u, p = c and mu = 1.
//      The value c* that the roots themselves have under U = u is never bad,
//      and if u cannot be produced at all, no value is bad.
// All clauses added here contain a new variable, and mu is only assumed, so
// that the solver can be rolled back to the CNF of the network afterwards.
void KlMan::ComputeFlex(const IdVec& U, const IdVec& V, vector<unsigned>& masks) {
  int n = (int)U.size(), m = (int)V.size();
  int nValues = 1 << m, nLeafValues = 1 << n;
  unsigned full = (m >= 5) ? 0xFFFFFFFFu : ((1u << (1u << m)) - 1u);
  Abc_Obj_t* pObj;
  int i;
  if (pSat_ == NULL) PrepareFlex();

  // transitive fanout of the roots
  int ts = tfoStamp_ = ++stamp_;
  stk_.clear();
  for (int j = 0; j < m; j++) {
    rootIdx_[V[j]] = j;
    tfoMark_[V[j]] = ts;
    stk_.push_back(V[j]);
  }
  while (!stk_.empty()) {
    int x = stk_.back();
    stk_.pop_back();
    for (int y : fanouts_[x])
      if (tfoMark_[y] != ts) {
        tfoMark_[y] = ts;
        stk_.push_back(y);
      }
  }
  // only the POs in the fanout of the roots can differ
  IdVec& drivers = drivers_;
  drivers.clear();
  int ps = ++stamp_;
  Abc_NtkForEachCo(pNtk_, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    if (tfoMark_[d] == ts && visit_[d] != ps) {
      visit_[d] = ps;
      drivers.push_back(d);
    }
  }
  // nodes of copy C': the part of the cones of these POs that is in the fanout of the roots
  nodesP_.clear();
  stk_ = drivers;
  for (int j = 0; j < m; j++)
    if (visit_[V[j]] != ps) {
      visit_[V[j]] = ps;
      stk_.push_back(V[j]);
    }
  while (!stk_.empty()) {
    int x = stk_.back();
    stk_.pop_back();
    nodesP_.push_back(x);
    if (rootIdx_[x] >= 0) continue;
    for (int j = 0; j < 2; j++) {
      int f = j ? fi1_[x] : fi0_[x];
      if (tfoMark_[f] == ts && visit_[f] != ps) {
        visit_[f] = ps;
        stk_.push_back(f);
      }
    }
  }
  const vector<int>& rk = rank_;
  sort(nodesP_.begin(), nodesP_.end(), [&rk](int a, int b) { return rk[a] < rk[b]; });

  // 1. simulation
  vector<unsigned> bad((size_t)nLeafValues, 0);
  uint64_t diff[SIM_WORDS];
  for (int c = 0; c < nValues && !drivers.empty(); c++) {
    SimulateCopy(c, m);
    for (int w = 0; w < SIM_WORDS; w++) diff[w] = 0;
    for (int d : drivers) {
      const uint64_t* x = &sim_[(size_t)d * SIM_WORDS];
      const uint64_t* y = &simY_[(size_t)d * SIM_WORDS];
      for (int w = 0; w < SIM_WORDS; w++) diff[w] |= x[w] ^ y[w];
    }
    for (int w = 0; w < SIM_WORDS; w++)
      for (uint64_t bits = diff[w]; bits; bits &= bits - 1) {
        uint64_t low = bits & (~bits + 1);
        int uv = 0;  // the leaf with the smallest ID is the MSB
        for (int j = 0; j < n; j++) uv = (uv << 1) | ((sim_[(size_t)U[j] * SIM_WORDS + w] & low) ? 1 : 0);
        bad[uv] |= 1u << c;
      }
  }
  // the root values that occur together with each leaf value in the patterns
  vector<int> cstar((size_t)nLeafValues, -1);
  for (int w = 0; w < SIM_WORDS; w++)
    for (int b = 0; b < 64; b++) {
      int uv = 0;
      for (int j = 0; j < n; j++) uv = (uv << 1) | (int)((sim_[(size_t)U[j] * SIM_WORDS + w] >> b) & 1);
      if (cstar[uv] >= 0) continue;
      int c = 0;
      for (int j = 0; j < m; j++) c = (c << 1) | (int)((sim_[(size_t)V[j] * SIM_WORDS + w] >> b) & 1);
      cstar[uv] = c;
    }

  // 2. SAT (not needed if all values but one are known to be bad for every u)
  bool fDone = true;
  for (int uv = 0; uv < nLeafValues; uv++)
    if (CountOnes64(bad[uv]) != nValues - 1) fDone = false;
  if (!fDone && !drivers.empty()) {
    int nVars = nBaseVars_;
    for (int x : nodesP_) {
      varY_[x] = nVars++;  // for a root: the free variable p_j
      varD_[x] = nVars++;
    }
    int varMu = nVars++;
    sat_solver_setnvars(pSat_, nVars);
    lit cl[4];
    for (int x : nodesP_) {
      lit ly = toLitCond(varY_[x], 0);
      lit lx = toLitCond(varX_[x], 0);
      lit ld = toLitCond(varD_[x], 0);
      // d <-> (y != x)
      cl[0] = lit_neg(ld), cl[1] = ly, cl[2] = lx;
      sat_solver_addclause(pSat_, cl, cl + 3);
      cl[0] = lit_neg(ld), cl[1] = lit_neg(ly), cl[2] = lit_neg(lx);
      sat_solver_addclause(pSat_, cl, cl + 3);
      cl[0] = ld, cl[1] = lit_neg(ly), cl[2] = lx;
      sat_solver_addclause(pSat_, cl, cl + 3);
      cl[0] = ld, cl[1] = ly, cl[2] = lit_neg(lx);
      sat_solver_addclause(pSat_, cl, cl + 3);
      if (rootIdx_[x] >= 0) continue;
      int f0 = fi0_[x], f1 = fi1_[x];
      bool t0 = (tfoMark_[f0] == ts), t1 = (tfoMark_[f1] == ts);
      lit la = toLitCond(t0 ? varY_[f0] : varX_[f0], fc0_[x]);
      lit lb = toLitCond(t1 ? varY_[f1] : varX_[f1], fc1_[x]);
      cl[0] = lit_neg(ly), cl[1] = la;
      sat_solver_addclause(pSat_, cl, cl + 2);
      cl[0] = lit_neg(ly), cl[1] = lb;
      sat_solver_addclause(pSat_, cl, cl + 2);
      cl[0] = ly, cl[1] = lit_neg(la), cl[2] = lit_neg(lb);
      sat_solver_addclause(pSat_, cl, cl + 3);
      // the node can differ only if a fanin differs
      int nl = 0;
      cl[nl++] = lit_neg(ld);
      if (t0) cl[nl++] = toLitCond(varD_[f0], 0);
      if (t1) cl[nl++] = toLitCond(varD_[f1], 0);
      sat_solver_addclause(pSat_, cl, cl + nl);
    }
    // mu -> some PO differs
    vector<lit> clause;
    clause.push_back(toLitCond(varMu, 1));
    for (int d : drivers) clause.push_back(toLitCond(varD_[d], 0));
    sat_solver_addclause(pSat_, clause.data(), clause.data() + clause.size());

    // Every undecided pair (u, c) is decided by SAT with U = u, p = c and
    // mu = 1 assumed: the pair is bad iff the formula is satisfiable.
    vector<lit> assump;
    for (int uv = 0; uv < nLeafValues; uv++) {
      if (CountOnes64(bad[uv]) == nValues - 1) continue;
      assump.clear();
      for (int j = 0; j < n; j++) assump.push_back(toLitCond(varX_[U[j]], !((uv >> (n - 1 - j)) & 1)));
      if (cstar[uv] < 0) {  // u did not occur in the patterns: can it be produced at all?
        if (sat_solver_solve(pSat_, assump.data(), assump.data() + n, 0, 0, 0, 0) != l_True)
          continue;  // no: everything is allowed
        int c = 0;
        for (int j = 0; j < m; j++) c = (c << 1) | sat_solver_var_value(pSat_, varX_[V[j]]);
        cstar[uv] = c;
      }
      // U = u implies that the roots have the value c* in copy C; saying so helps the solver
      assump.resize(n + 2 * m);
      for (int j = 0; j < m; j++) assump[n + j] = toLitCond(varX_[V[j]], !((cstar[uv] >> (m - 1 - j)) & 1));
      for (int c = 0; c < nValues; c++) {
        // forcing the roots to c* changes nothing
        if (c == cstar[uv] || ((bad[uv] >> c) & 1)) continue;
        for (int j = 0; j < m; j++) assump[n + m + j] = toLitCond(varY_[V[j]], !((c >> (m - 1 - j)) & 1));
        if (SolvePair(assump, n + 2 * m, U, uv, c, m, varMu, nVars)) bad[uv] |= 1u << c;
      }
    }
    sat_solver_rollback(pSat_);
  }

  masks.resize((size_t)nLeafValues);
  for (int uv = 0; uv < nLeafValues; uv++) masks[uv] = full & ~bad[uv];
  for (int j = 0; j < m; j++) rootIdx_[V[j]] = -1;
}

// Prints the KL cut (U, V), where V consists of the forced roots Vmin of the
// region and of some interior nodes.  masksMin is the flexibility of (U, Vmin).
// All fanouts of an interior node are in the region, so once the forced roots
// are replaced by constants, the value of such an extra root does not matter:
// (u, c) is in the flexibility of (U, V) iff (u, c restricted to Vmin) is in
// the flexibility of (U, Vmin).
void KlMan::PrintCut(const IdVec& U, const IdVec& V, const IdVec& Vmin, const vector<unsigned>& masksMin) {
  int m = (int)V.size();
  vector<int> cmin((size_t)1 << m, 0);
  for (int c = 0; c < (1 << m); c++) {
    size_t k = 0;
    for (int j = 0; j < m; j++)
      if (k < Vmin.size() && V[j] == Vmin[k]) {
        cmin[c] = (cmin[c] << 1) | ((c >> (m - 1 - j)) & 1);
        k++;
      }
  }
  for (size_t i = 0; i < V.size(); i++) printf("%s%d", i ? " " : "", V[i]);
  printf(":");
  for (int u : U) printf(" %d", u);
  printf(":");
  for (unsigned fMin : masksMin) {
    unsigned f = 0;
    for (int c = 0; c < (1 << m); c++)
      if ((fMin >> cmin[c]) & 1) f |= 1u << c;
    printf(" %X", f);
  }
  printf("\n");
}

// Prints the KL cuts (U, V) of one region: V consists of the forced roots and
// of any further region nodes, as long as |V| <= l.
void KlMan::EmitRec(const IdVec& U, const IdVec& Vmin, const vector<unsigned>& masksMin, const IdVec& extra, size_t pos, IdVec& picked) {
  IdVec V;
  merge(Vmin.begin(), Vmin.end(), picked.begin(), picked.end(), back_inserter(V));
  PrintCut(U, V, Vmin, masksMin);
  if ((int)V.size() == l_) return;
  for (size_t i = pos; i < extra.size(); i++) {
    picked.push_back(extra[i]);
    EmitRec(U, Vmin, masksMin, extra, i + 1, picked);
    picked.pop_back();
  }
}

void KlMan::EmitRegion(const IdVec& combo) {
  IdVec R, U, Vmin, extra, picked;
  for (int pi : combo) {
    const Piece& p = pieces_[pi];
    const int* q = &pool_[p.off];
    R.insert(R.end(), q, q + p.nR);
    U.insert(U.end(), q + p.nR, q + p.nR + p.nU);
    Vmin.insert(Vmin.end(), q + p.nR + p.nU, q + p.nR + p.nU + p.nV);
  }
  sort(R.begin(), R.end());
  sort(U.begin(), U.end());
  U.erase(unique(U.begin(), U.end()), U.end());
  sort(Vmin.begin(), Vmin.end());
  set_difference(R.begin(), R.end(), Vmin.begin(), Vmin.end(), back_inserter(extra));
  vector<unsigned> masksMin;
  ComputeFlex(U, Vmin, masksMin);
  EmitRec(U, Vmin, masksMin, extra, 0, picked);
}

void KlMan::Run() {
  BuildGraph();
  EnumerateCuts();
  // The maximum size for 1, 2, ..., l roots is computed in this order: the
  // results of the earlier stages bound the search of the later ones.
  for (L_ = 1; L_ <= l_; L_++) {
    pieces_.clear();
    pool_.clear();
    results_.clear();
    inc_ = B_[L_ - 1];
    EnumeratePieces();
    sorted_.resize(pieces_.size());
    for (size_t i = 0; i < sorted_.size(); i++) sorted_[i] = (int)i;
    const vector<Piece>& ps = pieces_;
    stable_sort(sorted_.begin(), sorted_.end(), [&ps](int a, int b) { return ps[a].nR > ps[b].nR; });
    best_ = inc_;
    Combine(0, 0, L_);
    B_[L_] = best_;
  }
  for (const IdVec& combo : results_) EmitRegion(combo);
  if (pSat_) sat_solver_delete(pSat_);
  pSat_ = NULL;
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l;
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
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > KL_KMAX || l < 1 || l > 5) {
    Abc_Print(-1, "k should be between 1 and %d, and l between 1 and 5.\n", (int)KL_KMAX);
    goto usage;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG. Run \"strash\" first.\n");
    return 1;
  }
  {
    KlMan man(pNtk, k, l);
    man.Run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts (at most k leaves and l roots) of the AIG\n");
  Abc_Print(-2, "\t        together with their flexibilities\n");
  Abc_Print(-2, "\t<k>   : the maximum number of leaves\n");
  Abc_Print(-2, "\t<l>   : the maximum number of roots\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
