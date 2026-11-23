// PA2: KL cut enumeration and flexibility computation
//
//   lsv_kl_flex [-v] <k> <l>
//
// Notation: for a KL cut (U, V), S = V u I(U, V) is the set of nodes inside the
// cut, so |S| is the size of the cut.  Out(S) denotes the nodes of S that drive
// a PO or have a fanout outside S.  Facts used below:
//   * every node of S \ V has all fanouts inside S (K4), hence Out(S) <= V;
//   * conversely, for fixed (S, U), every V with Out(S) <= V <= S and |V| <= l
//     is a KL cut with the same S and U (and hence the same size);
//   * for each root v, the leaves reached from v form a minimal k-feasible cut
//     of v, so S is the union of the cones of (root, cut) "candidates".
//
// Step 1a (pieces): starting from every candidate, repeatedly pick a K4
//        violation (an interior node w with a fanout outside S, or driving a
//        PO) and branch on the only two ways to fix it: make w a root, or add
//        a candidate whose cone covers the offending fanout.  Every violation-
//        free result is a valid KL cut ("piece").
// Step 1b (unions): every KL cut is a union of pieces, so pieces are combined
//        by a branch-and-bound search on the size, keeping the maximum ones.
// Step 2: the flexibility is computed once per maximum (S, U), for V = Out(S),
//        with a SAT solver (Glucose) on a miter (Aig_Man_t + CNF); the result
//        for every other admissible V follows directly (see Emit).  Random and
//        counter-example simulation rule out most disallowed values cheaply,
//        so the solver is mostly used to prove allowed values.

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "aig/aig/aig.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver.h"
#include "sat/glucose2/AbcGlucose2.h"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

const int KL_MAXK = 8;  // the spec guarantees k <= 6
const int KL_MAXL = 6;  // the spec guarantees l <= 4 (root masks are 2^l bits)

struct KlCut {
  int n;
  int leaf[KL_MAXK];
  uint64_t sig;
};

struct KlCand {  // a root with one of its minimal cuts
  int root;
  int nLeaf;
  int leaf[KL_MAXK];     // stored inline: the hot loop of step 1a reads it
  int innerBeg, nInner;  // into innerPool_: cone nodes, root included, leaves excluded
};

struct KlPiece {  // a valid KL cut produced by step 1a
  int sBeg, nS;  // into piecePool_
  int uBeg, nU;
  int oBeg, nO;  // Out(S)
};

struct KlMax {
  std::vector<int> S, U, Out;
};

class KlFlexSolver {
 public:
  KlFlexSolver(Abc_Ntk_t* pNtk, int k, int l, bool verbose)
      : pNtk_(pNtk), k_(k), l_(l), verbose_(verbose) {}
  void Run();

 private:
  Abc_Ntk_t* pNtk_;
  int k_, l_;
  bool verbose_;

  // ---- network snapshot ----
  int nObjs_ = 0;
  std::vector<int> topo_;  // AND nodes in topological order
  std::vector<int> pis_;
  std::vector<char> isPi_, isAnd_, drivesPo_;
  std::vector<int> fin0_, fin1_;
  std::vector<char> c0_, c1_;
  std::vector<std::vector<int>> fanouts_;  // AND fanouts only
  std::vector<int> tin_, tout_;            // Euler tour of the "shallowest fanin" forest
  std::vector<char> chainToPi_;

  // ---- candidates ----
  std::vector<int> innerPool_;
  std::vector<KlCand> cands_;
  std::vector<std::vector<int>> candsCovering_;  // node -> candidates whose cone contains it

  // ---- pieces ----
  std::vector<int> piecePool_;
  std::vector<KlPiece> pieces_;
  std::unordered_set<std::string> pieceKeys_;

  // ---- shared search state ----
  std::vector<int> cntS_, cntU_, rootCnt_, stamp_;
  int curStamp_ = 0;
  int sizeS_ = 0, nRoots_ = 0;
  std::vector<int> uList_;
  std::vector<int> chosen_;    // step 1a: candidates; step 1b: pieces
  std::vector<int> promoted_;  // step 1a: roots without own candidate
  std::vector<int> dfsStack_;
  std::vector<int> markF_, markW_;  // step 1a scratch marks
  int curMarkF_ = 0;

  // ---- step 1b ----
  std::vector<std::vector<int>> byLeafCnt_;  // nU -> piece indices (sorted desc by size)
  std::vector<std::vector<int>> pieceByLeaf_;
  int best_ = 0;
  std::vector<KlMax> maxCuts_;
  std::unordered_set<std::string> maxKeys_;

  // ---- statistics ----
  long nPieceNodes_ = 0, nUnionNodes_ = 0, nSatCalls_ = 0;

  void Snapshot();
  void BuildForest();
  void EnumerateCuts(std::vector<std::vector<KlCut>>& cuts);
  void BuildCandidates(const std::vector<std::vector<KlCut>>& cuts);

  bool LeafHasFreePath(int u);
  bool CheckK3();
  void AddLeaves(const int* p, int n);
  void RemoveLeaves(const int* p, int n, size_t uOld);
  void ComputeOut(const std::vector<int>& S, std::vector<int>& Out);
  static std::string MakeKey(const std::vector<int>& Out, const std::vector<int>& U);

  int CandLeafCheck(int ci);
  bool ApplyCand(int ci);
  void UndoCand(int ci, size_t uOld);
  void PieceSearch();
  void RecordPiece();

  void UnionSearch(int lastIdx);
  void TryPiece(int pi);
  void RecordUnion();

  void Emit(const KlMax& mc);
  void ComputeFlex(const std::vector<int>& V, const std::vector<int>& U, std::vector<char>& allowed);
};

// ---------------------------------------------------------------------------
// cut enumeration
// ---------------------------------------------------------------------------

static inline uint64_t SigOf(int id) { return 1ULL << (id & 63); }

static inline bool CutSubset(const KlCut& a, const KlCut& b) {  // a <= b ?
  if (a.n > b.n || (a.sig & ~b.sig)) return false;
  int i = 0, j = 0;
  while (i < a.n && j < b.n) {
    if (a.leaf[i] == b.leaf[j]) {
      ++i;
      ++j;
    } else if (a.leaf[i] > b.leaf[j]) {
      ++j;
    } else {
      return false;
    }
  }
  return i == a.n;
}

static inline bool CutMerge(const KlCut& a, const KlCut& b, int k, KlCut& r) {
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j >= b.n || (i < a.n && a.leaf[i] < b.leaf[j]))
      x = a.leaf[i++];
    else if (i >= a.n || b.leaf[j] < a.leaf[i])
      x = b.leaf[j++];
    else {
      x = a.leaf[i++];
      ++j;
    }
    if (n == k) return false;
    r.leaf[n++] = x;
  }
  r.n = n;
  r.sig = a.sig | b.sig;
  return true;
}

// Insert with dominance filtering: only cuts without a proper sub-cut remain,
// i.e. exactly the minimal cuts (dominated fanin cuts only produce dominated
// merged cuts, so filtering at every node loses no minimal cut).
static void CutInsert(std::vector<KlCut>& set, const KlCut& c) {
  for (const KlCut& e : set)
    if (CutSubset(e, c)) return;
  size_t w = 0;
  for (size_t i = 0; i < set.size(); ++i)
    if (!CutSubset(c, set[i])) set[w++] = set[i];
  set.resize(w);
  set.push_back(c);
}

void KlFlexSolver::Snapshot() {
  nObjs_ = Abc_NtkObjNumMax(pNtk_);
  isPi_.assign(nObjs_, 0);
  isAnd_.assign(nObjs_, 0);
  drivesPo_.assign(nObjs_, 0);
  fin0_.assign(nObjs_, -1);
  fin1_.assign(nObjs_, -1);
  c0_.assign(nObjs_, 0);
  c1_.assign(nObjs_, 0);
  fanouts_.assign(nObjs_, std::vector<int>());

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk_, pObj, i) {
    isPi_[Abc_ObjId(pObj)] = 1;
    pis_.push_back(Abc_ObjId(pObj));
  }
  Abc_NtkForEachPo(pNtk_, pObj, i) drivesPo_[Abc_ObjId(Abc_ObjFanin0(pObj))] = 1;

  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk_, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    if (!Abc_ObjIsNode(pObj) || Abc_ObjFaninNum(pObj) != 2) continue;
    int id = Abc_ObjId(pObj);
    isAnd_[id] = 1;
    fin0_[id] = Abc_ObjFaninId0(pObj);
    fin1_[id] = Abc_ObjFaninId1(pObj);
    c0_[id] = Abc_ObjFaninC0(pObj);
    c1_[id] = Abc_ObjFaninC1(pObj);
    topo_.push_back(id);
  }
  Vec_PtrFree(vNodes);
  for (int id : topo_) {
    fanouts_[fin0_[id]].push_back(id);
    if (fin1_[id] != fin0_[id]) fanouts_[fin1_[id]].push_back(id);
  }
}

// Each AND node points to its fanin closest to a PI.  Following these pointers
// gives a path to a PI; a leaf whose path contains no other leaf satisfies the
// second half of (K3) without any search.  The forest's Euler tour turns
// "w lies on u's path" into an ancestor test.
void KlFlexSolver::BuildForest() {
  const int INF = 1 << 29;
  std::vector<int> depth(nObjs_, INF), par(nObjs_, -1);
  for (int p : pis_) depth[p] = 0;
  for (int id : topo_) {
    int a = fin0_[id], b = fin1_[id];
    int pa = depth[a] <= depth[b] ? a : b;
    if (depth[pa] < INF) {
      depth[id] = depth[pa] + 1;
      par[id] = pa;
    }
  }
  std::vector<std::vector<int>> kids(nObjs_);
  for (int id : topo_)
    if (par[id] >= 0) kids[par[id]].push_back(id);
  tin_.assign(nObjs_, 0);
  tout_.assign(nObjs_, 0);
  chainToPi_.assign(nObjs_, 0);
  int timer = 0;
  std::vector<std::pair<int, size_t>> st;
  for (int r : pis_) {
    st.push_back(std::make_pair(r, (size_t)0));
    tin_[r] = timer++;
    chainToPi_[r] = 1;
    while (!st.empty()) {
      int x = st.back().first;
      size_t& it = st.back().second;
      if (it < kids[x].size()) {
        int y = kids[x][it++];
        tin_[y] = timer++;
        chainToPi_[y] = 1;
        st.push_back(std::make_pair(y, (size_t)0));
      } else {
        tout_[x] = timer++;
        st.pop_back();
      }
    }
  }
}

void KlFlexSolver::EnumerateCuts(std::vector<std::vector<KlCut>>& cuts) {
  cuts.assign(nObjs_, std::vector<KlCut>());
  for (int id : pis_) {
    KlCut c;
    c.n = 1;
    c.leaf[0] = id;
    c.sig = SigOf(id);
    cuts[id].push_back(c);
  }
  for (int id : topo_) {
    std::vector<KlCut>& res = cuts[id];
    const std::vector<KlCut>& a = cuts[fin0_[id]];
    const std::vector<KlCut>& b = cuts[fin1_[id]];
    KlCut m;
    for (const KlCut& ca : a)
      for (const KlCut& cb : b)
        if (CutMerge(ca, cb, k_, m)) CutInsert(res, m);
    KlCut t;  // trivial cut last (merged cuts never contain id itself)
    t.n = 1;
    t.leaf[0] = id;
    t.sig = SigOf(id);
    res.push_back(t);
  }
}

void KlFlexSolver::BuildCandidates(const std::vector<std::vector<KlCut>>& cuts) {
  std::vector<int> mark(nObjs_, 0);
  int curMark = 0;
  std::vector<int> stack;
  for (int v : topo_) {
    for (const KlCut& c : cuts[v]) {
      if (c.n == 1 && c.leaf[0] == v) continue;  // trivial cut
      ++curMark;
      for (int j = 0; j < c.n; ++j) mark[c.leaf[j]] = curMark;
      KlCand cand;
      cand.root = v;
      cand.nLeaf = c.n;
      cand.innerBeg = (int)innerPool_.size();
      bool ok = true;
      for (int j = 0; j < c.n; ++j) {
        cand.leaf[j] = c.leaf[j];
        if (!isPi_[c.leaf[j]] && !isAnd_[c.leaf[j]]) ok = false;  // leaves are PIs or ANDs
      }
      stack.clear();
      stack.push_back(v);
      mark[v] = curMark;
      while (ok && !stack.empty()) {
        int w = stack.back();
        stack.pop_back();
        if (!isAnd_[w]) {  // escaped the cut (cannot happen for real cuts)
          ok = false;
          break;
        }
        innerPool_.push_back(w);
        int f[2] = {fin0_[w], fin1_[w]};
        for (int x : f)
          if (mark[x] != curMark) {
            mark[x] = curMark;
            stack.push_back(x);
          }
      }
      if (!ok) {
        innerPool_.resize(cand.innerBeg);
        continue;
      }
      cand.nInner = (int)innerPool_.size() - cand.innerBeg;
      cands_.push_back(cand);
    }
  }
  candsCovering_.assign(nObjs_, std::vector<int>());
  for (int ci = 0; ci < (int)cands_.size(); ++ci) {
    const KlCand& c = cands_[ci];
    for (int q = 0; q < c.nInner; ++q) candsCovering_[innerPool_[c.innerBeg + q]].push_back(ci);
  }
}

// ---------------------------------------------------------------------------
// shared helpers
// ---------------------------------------------------------------------------

// Second half of (K3): leaf u has a path to a PI avoiding all other leaves.
// (The first half holds by construction: u is reached from its root.)
bool KlFlexSolver::LeafHasFreePath(int u) {
  if (isPi_[u]) return true;
  if (chainToPi_[u]) {
    bool blocked = false;
    for (int w : uList_)
      if (w != u && tin_[w] <= tin_[u] && tout_[u] <= tout_[w]) {
        blocked = true;
        break;
      }
    if (!blocked) return true;
  }
  ++curStamp_;
  dfsStack_.clear();
  dfsStack_.push_back(u);
  stamp_[u] = curStamp_;
  while (!dfsStack_.empty()) {
    int w = dfsStack_.back();
    dfsStack_.pop_back();
    if (!isAnd_[w]) continue;
    int f[2] = {fin0_[w], fin1_[w]};
    for (int x : f) {
      if (stamp_[x] == curStamp_) continue;
      stamp_[x] = curStamp_;
      if (cntU_[x]) continue;  // blocked by another leaf
      if (isPi_[x]) return true;
      dfsStack_.push_back(x);
    }
  }
  return false;
}

bool KlFlexSolver::CheckK3() {
  for (int u : uList_)
    if (!LeafHasFreePath(u)) return false;
  return true;
}

void KlFlexSolver::AddLeaves(const int* p, int n) {
  for (int q = 0; q < n; ++q)
    if (cntU_[p[q]]++ == 0) uList_.push_back(p[q]);
}

void KlFlexSolver::RemoveLeaves(const int* p, int n, size_t uOld) {
  for (int q = 0; q < n; ++q) --cntU_[p[q]];
  uList_.resize(uOld);
}

void KlFlexSolver::ComputeOut(const std::vector<int>& S, std::vector<int>& Out) {
  Out.clear();
  for (int w : S) {
    bool out = drivesPo_[w] || fanouts_[w].empty();
    for (size_t q = 0; !out && q < fanouts_[w].size(); ++q)
      if (!cntS_[fanouts_[w][q]]) out = true;
    if (out) Out.push_back(w);
  }
  std::sort(Out.begin(), Out.end());
}

std::string KlFlexSolver::MakeKey(const std::vector<int>& Out, const std::vector<int>& U) {
  std::string key;
  key.reserve((Out.size() + U.size() + 1) * sizeof(int));
  key.append((const char*)Out.data(), Out.size() * sizeof(int));
  int sep = -1;
  key.append((const char*)&sep, sizeof(int));
  key.append((const char*)U.data(), U.size() * sizeof(int));
  return key;
}

// ---------------------------------------------------------------------------
// step 1a: pieces
// ---------------------------------------------------------------------------

// Add candidate ci if it is consistent with the current cut: its root is new,
// its cone contains no current leaf, its new leaves are not inside the cut,
// and the size limits and (K3) still hold.
// Cheap part of the consistency test; returns the number of new leaves or -1.
int KlFlexSolver::CandLeafCheck(int ci) {
  const KlCand& c = cands_[ci];
  // a root inside S would have its (consistent) cone inside S: never useful
  if (rootCnt_[c.root] || cntS_[c.root] || nRoots_ + 1 > l_) return -1;
  const int* L = c.leaf;
  int nNew = 0;
  for (int q = 0; q < c.nLeaf; ++q) {
    if (cntU_[L[q]]) continue;
    if (cntS_[L[q]]) return -1;
    ++nNew;
  }
  if ((int)uList_.size() + nNew > k_) return -1;
  return nNew;
}

bool KlFlexSolver::ApplyCand(int ci) {
  const KlCand& c = cands_[ci];
  const int* L = c.leaf;
  const int* I = &innerPool_[c.innerBeg];
  int nNew = CandLeafCheck(ci);
  if (nNew < 0) return false;
  for (int q = 0; q < c.nInner; ++q)
    if (cntU_[I[q]]) return false;

  size_t uOld = uList_.size();
  chosen_.push_back(ci);
  rootCnt_[c.root]++;
  nRoots_++;
  for (int q = 0; q < c.nInner; ++q)
    if (cntS_[I[q]]++ == 0) ++sizeS_;
  AddLeaves(L, c.nLeaf);
  if ((nNew > 0 || chosen_.size() == 1) && !CheckK3()) {
    UndoCand(ci, uOld);
    return false;
  }
  return true;
}

void KlFlexSolver::UndoCand(int ci, size_t uOld) {
  const KlCand& c = cands_[ci];
  RemoveLeaves(c.leaf, c.nLeaf, uOld);
  for (int q = 0; q < c.nInner; ++q)
    if (--cntS_[innerPool_[c.innerBeg + q]] == 0) --sizeS_;
  rootCnt_[c.root]--;
  nRoots_--;
  chosen_.pop_back();
}

// At a violation w (an interior node with a fanout f outside S, or driving a
// PO), a valid extension either makes w a root or covers f by a new root's
// cone.  Any violating w and any of its external fanouts f give a complete
// branching, so the pair with the fewest covering candidates is chosen.
void KlFlexSolver::PieceSearch() {
  ++nPieceNodes_;
  int vw = -1, vf = -1, nViol = 0;
  bool mustPromote = false;
  size_t bestCover = (size_t)-1;
  ++curMarkF_;
  std::vector<int> F;  // all external fanouts of violating nodes
  for (size_t t = 0; t < chosen_.size(); ++t) {
    const KlCand& c = cands_[chosen_[t]];
    for (int q = 0; q < c.nInner; ++q) {
      int w = innerPool_[c.innerBeg + q];
      if (rootCnt_[w] || markW_[w] == curMarkF_) continue;
      bool viol = false;
      if (drivesPo_[w] || fanouts_[w].empty()) {
        viol = true;
        if (!mustPromote) {
          mustPromote = true;
          vw = w;
          vf = -1;
        }
      }
      for (int f : fanouts_[w]) {
        if (cntS_[f]) continue;
        viol = true;
        if (markF_[f] != curMarkF_) {
          markF_[f] = curMarkF_;
          F.push_back(f);
        }
        if (!mustPromote && candsCovering_[f].size() < bestCover) {
          bestCover = candsCovering_[f].size();
          vw = w;
          vf = f;
        }
      }
      if (viol) {
        markW_[w] = curMarkF_;
        ++nViol;
      }
    }
  }
  if (nViol == 0) {
    RecordPiece();
    return;
  }
  const int rem = l_ - nRoots_;
  if (rem <= 0) return;
  if (rem == 1 && nViol > 1 && mustPromote) return;  // one root cannot fix two nodes
  // fix 1: w becomes a root
  if (rem > 1 || nViol == 1) {
    rootCnt_[vw]++;
    nRoots_++;
    promoted_.push_back(vw);
    PieceSearch();
    promoted_.pop_back();
    nRoots_--;
    rootCnt_[vw]--;
  }
  // fix 2: a new root whose cone covers the fanout f
  if (vf < 0 || mustPromote) return;
  const int nF = (int)F.size();
  const std::vector<int>& cover = candsCovering_[vf];
  for (int ci : cover) {
    if (CandLeafCheck(ci) < 0) continue;
    if (rem == 1) {  // the last root has to cover every external fanout
      const KlCand& c = cands_[ci];
      if (c.nInner < nF) continue;
      ++curMarkF_;  // (marks are reused by the recursion, so refresh them)
      for (int f : F) markF_[f] = curMarkF_;
      int hit = 0;
      for (int q = 0; q < c.nInner; ++q)
        if (markF_[innerPool_[c.innerBeg + q]] == curMarkF_) ++hit;
      if (hit < nF) continue;
    }
    size_t uOld = uList_.size();
    if (!ApplyCand(ci)) continue;
    PieceSearch();
    UndoCand(ci, uOld);
  }
}

void KlFlexSolver::RecordPiece() {
  std::vector<int> S, U(uList_), Out;
  ++curStamp_;
  for (int ci : chosen_) {
    const KlCand& c = cands_[ci];
    for (int q = 0; q < c.nInner; ++q) {
      int w = innerPool_[c.innerBeg + q];
      if (stamp_[w] != curStamp_) {
        stamp_[w] = curStamp_;
        S.push_back(w);
      }
    }
  }
  std::sort(S.begin(), S.end());
  std::sort(U.begin(), U.end());
  ComputeOut(S, Out);
  if (!pieceKeys_.insert(MakeKey(Out, U)).second) return;
  KlPiece p;
  p.sBeg = (int)piecePool_.size();
  p.nS = (int)S.size();
  piecePool_.insert(piecePool_.end(), S.begin(), S.end());
  p.uBeg = (int)piecePool_.size();
  p.nU = (int)U.size();
  piecePool_.insert(piecePool_.end(), U.begin(), U.end());
  p.oBeg = (int)piecePool_.size();
  p.nO = (int)Out.size();
  piecePool_.insert(piecePool_.end(), Out.begin(), Out.end());
  pieces_.push_back(p);
}

// ---------------------------------------------------------------------------
// step 1b: unions of pieces
// ---------------------------------------------------------------------------

void KlFlexSolver::TryPiece(int pi) {
  const KlPiece& p = pieces_[pi];
  const int* S = &piecePool_[p.sBeg];
  const int* U = &piecePool_[p.uBeg];
  const int* O = &piecePool_[p.oBeg];
  int nNewS = 0, nNewU = 0, nNewR = 0;
  for (int q = 0; q < p.nS; ++q) {
    if (cntU_[S[q]]) return;
    if (!cntS_[S[q]]) ++nNewS;
  }
  if (nNewS == 0) return;  // adds nothing
  for (int q = 0; q < p.nU; ++q) {
    if (cntU_[U[q]]) continue;
    if (cntS_[U[q]]) return;
    ++nNewU;
  }
  if ((int)uList_.size() + nNewU > k_) return;
  for (int q = 0; q < p.nO; ++q)
    if (!rootCnt_[O[q]]) ++nNewR;
  if (nRoots_ + nNewR > l_) return;

  ++nUnionNodes_;
  size_t uOld = uList_.size();
  chosen_.push_back(pi);
  for (int q = 0; q < p.nS; ++q)
    if (cntS_[S[q]]++ == 0) ++sizeS_;
  for (int q = 0; q < p.nO; ++q)
    if (rootCnt_[O[q]]++ == 0) ++nRoots_;
  AddLeaves(U, p.nU);

  if (nNewU == 0 || CheckK3()) {
    RecordUnion();
    UnionSearch(pi);
  }

  RemoveLeaves(U, p.nU, uOld);
  for (int q = 0; q < p.nO; ++q)
    if (--rootCnt_[O[q]] == 0) --nRoots_;
  for (int q = 0; q < p.nS; ++q)
    if (--cntS_[S[q]] == 0) --sizeS_;
  chosen_.pop_back();
}

// Pieces are indexed in descending size order; a union is generated once as
// an increasing index sequence.  Every further piece adds at least one root,
// which gives the bound sizeS + (l - |V|) * size(next) on the final size.
void KlFlexSolver::UnionSearch(int lastIdx) {
  if (nRoots_ >= l_) return;
  const int rem = l_ - nRoots_;
  const int budget = k_ - (int)uList_.size();
  // (a) pieces with at most `budget` leaves (may be disjoint from U)
  for (int t = 1; t <= budget && t < (int)byLeafCnt_.size(); ++t) {
    const std::vector<int>& lst = byLeafCnt_[t];
    size_t from = std::upper_bound(lst.begin(), lst.end(), lastIdx) - lst.begin();
    for (size_t q = from; q < lst.size(); ++q) {
      int pi = lst[q];
      if (sizeS_ + rem * pieces_[pi].nS < best_) break;
      TryPiece(pi);
    }
  }
  // (b) pieces with more leaves must share a leaf with U
  if (uList_.empty()) return;
  std::vector<int> extra;
  for (int u : uList_) {
    const std::vector<int>& lst = pieceByLeaf_[u];
    size_t from = std::upper_bound(lst.begin(), lst.end(), lastIdx) - lst.begin();
    for (size_t q = from; q < lst.size(); ++q) {
      int pi = lst[q];
      if (sizeS_ + rem * pieces_[pi].nS < best_) break;
      if (pieces_[pi].nU > budget) extra.push_back(pi);
    }
  }
  std::sort(extra.begin(), extra.end());
  extra.erase(std::unique(extra.begin(), extra.end()), extra.end());
  for (int pi : extra)
    if (sizeS_ + rem * pieces_[pi].nS >= best_) TryPiece(pi);
}

void KlFlexSolver::RecordUnion() {
  if (sizeS_ < best_) return;
  KlMax mc;
  ++curStamp_;
  for (int pi : chosen_) {
    const KlPiece& p = pieces_[pi];
    for (int q = 0; q < p.nS; ++q) {
      int w = piecePool_[p.sBeg + q];
      if (stamp_[w] != curStamp_) {
        stamp_[w] = curStamp_;
        mc.S.push_back(w);
      }
    }
  }
  std::sort(mc.S.begin(), mc.S.end());
  mc.U = uList_;
  std::sort(mc.U.begin(), mc.U.end());
  ComputeOut(mc.S, mc.Out);
  if (sizeS_ > best_) {
    best_ = sizeS_;
    maxCuts_.clear();
    maxKeys_.clear();
  }
  if (maxKeys_.insert(MakeKey(mc.Out, mc.U)).second) maxCuts_.push_back(mc);
}

// ---------------------------------------------------------------------------
// step 2: flexibility
// ---------------------------------------------------------------------------

static std::string MaskToHex(const std::vector<char>& bits) {
  std::string s;
  int nDigits = ((int)bits.size() + 3) / 4;
  for (int d = nDigits - 1; d >= 0; --d) {
    int v = 0;
    for (int b = 3; b >= 0; --b) {
      int idx = d * 4 + b;
      v = (v << 1) | ((idx < (int)bits.size() && bits[idx]) ? 1 : 0);
    }
    if (s.empty() && v == 0) continue;
    s.push_back("0123456789ABCDEF"[v]);
  }
  return s.empty() ? std::string("0") : s;
}

static inline uint64_t XorShift(uint64_t& s) {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}

// allowed[u * 2^m + c] = 1 iff c is in A(u) for the root set V.
void KlFlexSolver::ComputeFlex(const std::vector<int>& V, const std::vector<int>& U, std::vector<char>& allowed) {
  const int n = (int)U.size(), m = (int)V.size();
  const int nU = 1 << n, nC = 1 << m;
  std::vector<int> rootIdx(nObjs_, -1);
  for (int j = 0; j < m; ++j) rootIdx[V[j]] = j;

  // ---- simulation data: transitive fanout of V and the POs it reaches ----
  std::vector<char> inTfo(nObjs_, 0);
  std::vector<int> tfo;
  for (int id : topo_)
    if (rootIdx[id] >= 0 || inTfo[fin0_[id]] || inTfo[fin1_[id]]) {
      inTfo[id] = 1;
      tfo.push_back(id);
    }
  std::vector<std::pair<int, int>> pos;  // (driver, complement) of all POs
  {
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachPo(pNtk_, pObj, i) pos.push_back(std::make_pair(Abc_ObjFaninId0(pObj), Abc_ObjFaninC0(pObj)));
  }
  std::vector<int> tfoPoDrivers;
  for (auto& pr : pos)
    if (inTfo[pr.first]) tfoPoDrivers.push_back(pr.first);

  std::vector<char> excl(nU * nC, 0), produced(nU, 0);
  std::vector<int> rootVal(nU, -1);

  const int constId = Abc_ObjId(Abc_AigConst1(pNtk_));
  // Simulate W words of PI patterns (only the first nBits bits are used).
  auto simulate = [&](const std::vector<uint64_t>& piWords, int W, int nBits) {
    std::vector<uint64_t> val((size_t)nObjs_ * W, 0), fv((size_t)nObjs_ * W, 0);
    for (int w = 0; w < W; ++w) val[(size_t)constId * W + w] = ~0ULL;
    for (size_t i = 0; i < pis_.size(); ++i)
      for (int w = 0; w < W; ++w) val[(size_t)pis_[i] * W + w] = piWords[i * W + w];
    for (int id : topo_)
      for (int w = 0; w < W; ++w) {
        uint64_t a = val[(size_t)fin0_[id] * W + w] ^ (c0_[id] ? ~0ULL : 0);
        uint64_t b = val[(size_t)fin1_[id] * W + w] ^ (c1_[id] ? ~0ULL : 0);
        val[(size_t)id * W + w] = a & b;
      }
    // per pattern leaf/root values
    std::vector<int> uIdx(W * 64, 0), rIdx(W * 64, 0);
    for (int b = 0; b < nBits; ++b) {
      int w = b >> 6, s = b & 63;
      int ui = 0, ri = 0;
      for (int j = 0; j < n; ++j) ui = (ui << 1) | (int)((val[(size_t)U[j] * W + w] >> s) & 1);
      for (int j = 0; j < m; ++j) ri = (ri << 1) | (int)((val[(size_t)V[j] * W + w] >> s) & 1);
      uIdx[b] = ui;
      rIdx[b] = ri;
      produced[ui] = 1;
      rootVal[ui] = ri;
    }
    for (int c = 0; c < nC; ++c) {
      for (int id : tfo)
        for (int w = 0; w < W; ++w) {
          uint64_t r;
          int j = rootIdx[id];
          if (j >= 0) {
            r = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0;
          } else {
            int f0 = fin0_[id], f1 = fin1_[id];
            uint64_t a = (inTfo[f0] ? fv[(size_t)f0 * W + w] : val[(size_t)f0 * W + w]) ^ (c0_[id] ? ~0ULL : 0);
            uint64_t b = (inTfo[f1] ? fv[(size_t)f1 * W + w] : val[(size_t)f1 * W + w]) ^ (c1_[id] ? ~0ULL : 0);
            r = a & b;
          }
          fv[(size_t)id * W + w] = r;
        }
      for (int w = 0; w < W; ++w) {
        uint64_t diff = 0;
        for (int d : tfoPoDrivers) diff |= val[(size_t)d * W + w] ^ fv[(size_t)d * W + w];
        while (diff) {
          int s = __builtin_ctzll(diff);
          diff &= diff - 1;
          int b = w * 64 + s;
          if (b < nBits) excl[uIdx[b] * nC + c] = 1;
        }
      }
    }
  };

  {
    const int W = 8;
    uint64_t seed = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)V[0] << 20) ^ (uint64_t)U[0];
    std::vector<uint64_t> piWords(pis_.size() * W);
    for (auto& x : piWords) x = XorShift(seed);
    simulate(piWords, W, W * 64);
  }

  // proved[u * nC + c]: c is proved to be in A(u); unprod[u]: no PI assignment
  // produces u.
  std::vector<char> proved(nU * nC, 0), unprod(nU, 0);
  auto pending = [&](int uv, int cv) {
    return !excl[uv * nC + cv] && !proved[uv * nC + cv] && cv != rootVal[uv];  // (the original value is always allowed)
  };

  auto solveBudget = [&](bmcg2_sat_solver* s, std::vector<int>& lits, int nLits, int budget) {
    bmcg2_sat_solver_set_conflict_budget(s, budget);
    ++nSatCalls_;
    return bmcg2_sat_solver_solve(s, &lits[0], nLits);
  };

  // ---- exact miter for whatever simulation left open ----
  bool needGlobal = false;
  for (int uv = 0; uv < nU && !needGlobal; ++uv) {
    if (!produced[uv]) needGlobal = !unprod[uv];
    else
      for (int cv = 0; cv < nC && !needGlobal; ++cv) needGlobal = pending(uv, cv);
  }
  if (needGlobal) {
    // copy C, and copy C' with the roots replaced by new PIs
    Aig_Man_t* p = Aig_ManStart(2 * nObjs_ + 100);
    std::vector<Aig_Obj_t*> mC(nObjs_, (Aig_Obj_t*)NULL), mP(nObjs_, (Aig_Obj_t*)NULL);
    mC[constId] = mP[constId] = Aig_ManConst1(p);
    for (int id : pis_) mC[id] = mP[id] = Aig_ObjCreateCi(p);
    const int nPis = (int)pis_.size();
    std::vector<Aig_Obj_t*> pIn(m);
    for (int j = 0; j < m; ++j) pIn[j] = Aig_ObjCreateCi(p);
    for (int id : topo_) {
      mC[id] = Aig_And(p, Aig_NotCond(mC[fin0_[id]], c0_[id]), Aig_NotCond(mC[fin1_[id]], c1_[id]));
      if (rootIdx[id] >= 0)
        mP[id] = pIn[rootIdx[id]];
      else if (!inTfo[id])
        mP[id] = mC[id];
      else
        mP[id] = Aig_And(p, Aig_NotCond(mP[fin0_[id]], c0_[id]), Aig_NotCond(mP[fin1_[id]], c1_[id]));
    }
    Aig_Obj_t* mu = Aig_ManConst0(p);
    for (auto& pr : pos)
      if (inTfo[pr.first]) mu = Aig_Or(p, mu, Aig_Exor(p, mC[pr.first], mP[pr.first]));
    Aig_ObjCreateCo(p, mu);
    for (int j = 0; j < n; ++j) Aig_ObjCreateCo(p, mC[U[j]]);
    Aig_ManCleanup(p);

    Cnf_Dat_t* pCnf = Cnf_Derive(p, Aig_ManCoNum(p));
    // Glucose: noticeably stronger than the basic solver on the UNSAT queries
    bmcg2_sat_solver* pSat = bmcg2_sat_solver_start();
    bmcg2_sat_solver_set_nvars(pSat, pCnf->nVars);
    for (int i = 0; i < pCnf->nClauses; ++i)
      bmcg2_sat_solver_addclause(pSat, pCnf->pClauses[i], (int)(pCnf->pClauses[i + 1] - pCnf->pClauses[i]));
    const int muVar = pCnf->pVarNums[Aig_ManCo(p, 0)->Id];
    std::vector<int> uVar(n), pVar(m), xVar(nPis);
    for (int j = 0; j < n; ++j) uVar[j] = pCnf->pVarNums[Aig_ManCo(p, 1 + j)->Id];
    for (int j = 0; j < m; ++j) pVar[j] = pCnf->pVarNums[Aig_ManCi(p, nPis + j)->Id];
    for (int i = 0; i < nPis; ++i) xVar[i] = pCnf->pVarNums[Aig_ManCi(p, i)->Id];

    // simulate the PI assignment of a satisfying model
    auto learnFromModel = [&]() {
      std::vector<uint64_t> piWords(nPis);
      for (int i = 0; i < nPis; ++i) piWords[i] = bmcg2_sat_solver_read_cex_varvalue(pSat, xVar[i]) ? 1ULL : 0ULL;
      simulate(piWords, 1, 1);
    };

    std::vector<int> lits(n + m + 1);
    for (int uv = 0; uv < nU; ++uv) {
      for (int j = 0; j < n; ++j) lits[j] = Abc_Var2Lit(uVar[j], !((uv >> (n - 1 - j)) & 1));
      if (!produced[uv]) {
        if (unprod[uv] || solveBudget(pSat, lits, n, 0) != l_True) {
          unprod[uv] = 1;
          continue;
        }
        learnFromModel();
      }
      lits[n + m] = Abc_Var2Lit(muVar, 0);
      for (int cv = 0; cv < nC; ++cv) {
        if (!pending(uv, cv)) continue;
        for (int j = 0; j < m; ++j) lits[n + j] = Abc_Var2Lit(pVar[j], !((cv >> (m - 1 - j)) & 1));
        if (solveBudget(pSat, lits, n + m + 1, 0) == l_True) {
          excl[uv * nC + cv] = 1;
          learnFromModel();
        } else {
          proved[uv * nC + cv] = 1;
        }
      }
    }
    bmcg2_sat_solver_stop(pSat);
    Cnf_DataFree(pCnf);
    Aig_ManStop(p);
  }
  if (verbose_) {
    int np = 0, nq = 0;
    for (int uv = 0; uv < nU; ++uv) np += produced[uv];
    for (char x : proved) nq += x;
    fprintf(stderr, "[kl]   flex |V|=%d |U|=%d tfo=%zu produced=%d/%d proved-allowed=%d global=%d\n", m, n,
            tfo.size(), np, nU, nq, (int)needGlobal);
  }

  allowed.assign((size_t)nU * nC, 1);
  for (int uv = 0; uv < nU; ++uv)
    if (produced[uv])
      for (int cv = 0; cv < nC; ++cv) allowed[(size_t)uv * nC + cv] = !excl[uv * nC + cv];
}

// Print every V with Out(S) <= V <= S and |V| <= l.
//
// Only the nodes of Out(S) are observed outside S, and Out(S) <= V, so forcing
// V to c affects the POs only through the part of c on Out(S); the remaining
// roots are unobservable.  Hence A_V(u) = { c : c restricted to Out(S) is in
// A_Out(S)(u) }, and one flexibility computation per (S, U) suffices.
void KlFlexSolver::Emit(const KlMax& mc) {
  const int n = (int)mc.U.size(), nU = 1 << n;
  const int mo = (int)mc.Out.size(), nCo = 1 << mo;
  std::vector<char> allowedOut;
  ComputeFlex(mc.Out, mc.U, allowedOut);

  std::string leafStr;
  for (int j = 0; j < n; ++j) leafStr += " " + std::to_string(mc.U[j]);

  std::vector<int> opt;
  for (int w : mc.S)
    if (!std::binary_search(mc.Out.begin(), mc.Out.end(), w)) opt.push_back(w);

  auto print = [&](const std::vector<int>& pick) {
    std::vector<int> V(mc.Out);
    V.insert(V.end(), pick.begin(), pick.end());
    std::sort(V.begin(), V.end());
    const int m = (int)V.size(), nC = 1 << m;
    std::vector<int> outPos;  // positions of Out(S) inside V (both sorted)
    for (int j = 0; j < m; ++j)
      if (std::binary_search(mc.Out.begin(), mc.Out.end(), V[j])) outPos.push_back(j);
    std::vector<int> proj(nC);  // c over V -> its restriction to Out(S)
    for (int c = 0; c < nC; ++c) {
      int o = 0;
      for (int j : outPos) o = (o << 1) | ((c >> (m - 1 - j)) & 1);
      proj[c] = o;
    }
    std::string line;
    for (int j = 0; j < m; ++j) line += (j ? " " : "") + std::to_string(V[j]);
    line += ":" + leafStr + ":";
    std::vector<char> bits(nC);
    for (int u = 0; u < nU; ++u) {
      for (int c = 0; c < nC; ++c) bits[c] = allowedOut[(size_t)u * nCo + proj[c]];
      line += " " + MaskToHex(bits);
    }
    printf("%s\n", line.c_str());
  };

  std::vector<int> pick;
  struct Rec {
    static void go(const std::vector<int>& opt, int start, int left, std::vector<int>& pick,
                   const std::function<void(const std::vector<int>&)>& f) {
      f(pick);
      if (left == 0) return;
      for (int i = start; i < (int)opt.size(); ++i) {
        pick.push_back(opt[i]);
        go(opt, i + 1, left - 1, pick, f);
        pick.pop_back();
      }
    }
  };
  Rec::go(opt, 0, l_ - mo, pick, print);
}

void KlFlexSolver::Run() {
  abctime t0 = Abc_Clock();
  auto secs = [&]() { return 1.0 * (Abc_Clock() - t0) / CLOCKS_PER_SEC; };
  Snapshot();
  BuildForest();
  {
    std::vector<std::vector<KlCut>> cuts;
    EnumerateCuts(cuts);
    BuildCandidates(cuts);
  }
  if (verbose_)
    fprintf(stderr, "[kl] nodes=%d candidates=%zu cone-entries=%zu  %.2fs\n", (int)topo_.size(), cands_.size(),
            innerPool_.size(), secs());

  cntS_.assign(nObjs_, 0);
  cntU_.assign(nObjs_, 0);
  rootCnt_.assign(nObjs_, 0);
  stamp_.assign(nObjs_, 0);
  markF_.assign(nObjs_, 0);
  markW_.assign(nObjs_, 0);

  // step 1a
  for (int ci = 0; ci < (int)cands_.size(); ++ci) {
    size_t uOld = uList_.size();
    if (!ApplyCand(ci)) continue;
    PieceSearch();
    UndoCand(ci, uOld);
  }
  if (verbose_)
    fprintf(stderr, "[kl] pieces=%zu search-nodes=%ld  %.2fs\n", pieces_.size(), nPieceNodes_, secs());

  // step 1b
  std::vector<int> order(pieces_.size());
  for (size_t i = 0; i < order.size(); ++i) order[i] = (int)i;
  std::stable_sort(order.begin(), order.end(),
                   [&](int a, int b) { return pieces_[a].nS > pieces_[b].nS; });
  {
    std::vector<KlPiece> sorted(pieces_.size());
    for (size_t i = 0; i < order.size(); ++i) sorted[i] = pieces_[order[i]];
    pieces_.swap(sorted);
  }
  byLeafCnt_.assign(k_ + 1, std::vector<int>());
  pieceByLeaf_.assign(nObjs_, std::vector<int>());
  for (int pi = 0; pi < (int)pieces_.size(); ++pi) {
    byLeafCnt_[pieces_[pi].nU].push_back(pi);
    for (int q = 0; q < pieces_[pi].nU; ++q) pieceByLeaf_[piecePool_[pieces_[pi].uBeg + q]].push_back(pi);
  }
  UnionSearch(-1);
  if (verbose_)
    fprintf(stderr, "[kl] max-size=%d max-(S,U)=%zu union-nodes=%ld  %.2fs\n", best_, maxCuts_.size(),
            nUnionNodes_, secs());

  // step 2
  for (const KlMax& mc : maxCuts_) Emit(mc);
  fflush(stdout);
  if (verbose_) fprintf(stderr, "[kl] sat-calls=%ld  %.2fs\n", nSatCalls_, secs());
}

// ---------------------------------------------------------------------------
// command
// ---------------------------------------------------------------------------

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  bool verbose = false;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "vh")) != EOF) {
    switch (c) {
      case 'v':
        verbose = true;
        break;
      case 'h':
      default:
        goto usage;
    }
  }
  if (argc - globalUtilOptind != 2) goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG; run \"strash\" first.\n");
    return 1;
  }
  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 1 || k > KL_MAXK || l < 1 || l > KL_MAXL) {
      Abc_Print(-1, "Require 1 <= k <= %d and 1 <= l <= %d.\n", KL_MAXK, KL_MAXL);
      return 1;
    }
    KlFlexSolver solver(pNtk, k, l, verbose);
    solver.Run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-vh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts (|U| <= k, |V| <= l) and their flexibility\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

void KlInit(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void KlDestroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t klFrameInitializer = {KlInit, KlDestroy};

struct KlRegistrationManager {
  KlRegistrationManager() { Abc_FrameAddInitializer(&klFrameInitializer); }
} klRegistrationManager;

}  // namespace
