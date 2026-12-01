// lsv_kl_flex <k> <l>
//
// Prints every maximum KL cut (U, V) of the current AIG with |U| <= k leaves and
// |V| <= l roots, together with its flexibility.
//
// Regions.  For a KL cut (U, V) let S be the set of nodes "inside" the cut, i.e.
// the roots and the interior.  S determines the cut almost completely:
//   * U is exactly the set of fanins of S that are outside of S;
//   * the nodes of S that have a fanout outside of S (or drive a PO) are called
//     the exits of S, and (K4) says that every exit is a root.  Any other node
//     of S may or may not be declared a root; the size |S| stays the same.
// Hence the KL cuts are the pairs (S, V) with exits(S) <= V <= S, and it is
// enough to enumerate the regions S once, with V = exits(S).
//
// Enumeration.  Every root r reaches a set of leaves without passing another
// leaf; this set is an irredundant cut C_r of r, and S is the union of the
// cones between r and C_r.  A region is therefore a set of (root, cut) pairs.
// The search adds the pairs in decreasing topological order of the roots, so
// that every region is generated exactly once, and it prunes with (K4): the
// fanouts of a node have a higher rank than the node, so when the current root
// has rank rho, a node of S with a fanout that is outside of S and above rho
// can only be repaired by making it a root itself.  Partial regions that cannot
// reach the best size found so far are dropped as well; once all k leaves are
// used, the nodes that later roots can add are bounded by the largest cone of
// a cut within the leaves.  The first pair of a region is a unit of work, and
// the units are distributed over threads that share the best size.
//
// Flexibility.  Forcing a root that is not an exit cannot be observed, so the
// flexibility of (U, V) follows from the flexibility of (U, exits(S)).  A root
// value c is missing in A(u) iff some PI assignment produces the leaf value u
// and changes a PO when the roots are forced to c.  Such assignments are
// searched by random simulation first; what simulation cannot settle is decided
// by unit propagation on the AIG and finally by SAT (see the section below).
// The regions are independent of each other and are distributed over threads.

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"

// Kissat decides the SAT questions that are too hard for the solver above.
#if defined(__has_include)
#if __has_include("sat/kissat/kissat.h")
#include "sat/kissat/kissat.h"
#define LSV_KL_USE_KISSAT
#endif
#endif

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#if defined(ABC_USE_PTHREADS) && !defined(_WIN32)
#define LSV_KL_USE_THREADS
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#endif

namespace {

const int LSV_KL_MAX_K = 8;          // largest number of leaves supported
const int LSV_KL_MAX_L = 6;          // largest number of roots: a mask has 2^l <= 64 bits
const int LSV_KL_SIM_WORDS = 64;     // words of random patterns shared by all regions
const int LSV_KL_SIM_FIRST = 4;      // ... of which these are tried first
const int LSV_KL_TMP_WORDS = 2;      // words of patterns that are generated on demand
const int LSV_KL_POOL_WORDS = 16;    // words of patterns that settled a hard question
const int LSV_KL_CONF_LIMIT = 2000;  // conflicts before a SAT question counts as hard
const int LSV_KL_MAX_THREADS = 8;
// The assignment allows 10 minutes per test case.  After this many seconds,
// the questions that are not decided yet are given up (see Lsv_KlFlex_t).
const double LSV_KL_TIME_LIMIT = 540;

// The reading of the interior I(U, V) in (K4).  The implementation guidelines
// say that the nodes visited by the traversal from V that stops at U form the
// interior (false).  Read literally, Definition 1 also counts the nodes on a
// path from a root to a leaf that passes another leaf (true); then a cut with
// such a node always violates (K4).  The option -i toggles this default.
const bool LSV_KL_LITERAL_INTERIOR = false;

enum { LSV_OBJ_OTHER = 0, LSV_OBJ_CI = 1, LSV_OBJ_AND = 2 };

static inline double Lsv_KlNow() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

//----------------------------------------------------------------------------
// Network
//----------------------------------------------------------------------------

// The structure of the AIG; "rank" is the position of an AND node in a
// topological order.
struct Lsv_KlNtk_t {
  int nObjs;
  std::vector<unsigned char> vType;   // LSV_OBJ_*
  std::vector<unsigned char> vCompl;  // bit i: fanin i is complemented
  std::vector<int> vFan0, vFan1;
  std::vector<int> vRank;             // -1 if not an AND node
  std::vector<int> vOrder;            // AND nodes by rank
  std::vector<int> vFoBeg, vFoList;   // AND fanouts of every object
  std::vector<int> vCoNum;            // number of COs driven by every object
  std::vector<int> vCis;

  bool Init(Abc_Ntk_t* pNtk);
};

// Gives the classes below read access to the network under the same names.
struct Lsv_KlNtkRef_t {
  explicit Lsv_KlNtkRef_t(const Lsv_KlNtk_t& n)
      : nObjs(n.nObjs), vType(n.vType), vCompl(n.vCompl), vFan0(n.vFan0), vFan1(n.vFan1),
        vRank(n.vRank), vOrder(n.vOrder), vFoBeg(n.vFoBeg), vFoList(n.vFoList),
        vCoNum(n.vCoNum), vCis(n.vCis) {}
  int FanoutNum(int id) const { return vFoBeg[id + 1] - vFoBeg[id]; }

  const int nObjs;
  const std::vector<unsigned char>& vType;
  const std::vector<unsigned char>& vCompl;
  const std::vector<int>& vFan0;
  const std::vector<int>& vFan1;
  const std::vector<int>& vRank;
  const std::vector<int>& vOrder;
  const std::vector<int>& vFoBeg;
  const std::vector<int>& vFoList;
  const std::vector<int>& vCoNum;
  const std::vector<int>& vCis;
};

// Returns false if the network is not a structurally hashed AIG.
bool Lsv_KlNtk_t::Init(Abc_Ntk_t* pNtk) {
  Abc_Obj_t* pObj;
  int i;
  nObjs = Abc_NtkObjNumMax(pNtk);
  vType.assign(nObjs, LSV_OBJ_OTHER);
  vCompl.assign(nObjs, 0);
  vFan0.assign(nObjs, -1);
  vFan1.assign(nObjs, -1);
  vRank.assign(nObjs, -1);
  vCoNum.assign(nObjs, 0);
  Abc_NtkForEachCi(pNtk, pObj, i) {
    vType[Abc_ObjId(pObj)] = LSV_OBJ_CI;
    vCis.push_back(Abc_ObjId(pObj));
  }
  Abc_NtkForEachNode(pNtk, pObj, i) {
    if (!Abc_AigNodeIsAnd(pObj)) continue;
    int id = Abc_ObjId(pObj);
    vType[id] = LSV_OBJ_AND;
    vFan0[id] = Abc_ObjFaninId0(pObj);
    vFan1[id] = Abc_ObjFaninId1(pObj);
    vCompl[id] = (unsigned char)(Abc_ObjFaninC0(pObj) | (Abc_ObjFaninC1(pObj) << 1));
  }
  Abc_NtkForEachCo(pNtk, pObj, i) vCoNum[Abc_ObjFaninId0(pObj)]++;

  // An AND node of a structurally hashed AIG has two distinct fanins that are
  // CIs or AND nodes (never the constant node).
  for (int id = 0; id < nObjs; id++) {
    if (vType[id] != LSV_OBJ_AND) continue;
    if (vType[vFan0[id]] == LSV_OBJ_OTHER || vType[vFan1[id]] == LSV_OBJ_OTHER ||
        vFan0[id] == vFan1[id])
      return false;
  }

  // fanout lists
  vFoBeg.assign(nObjs + 1, 0);
  for (int id = 0; id < nObjs; id++) {
    if (vType[id] != LSV_OBJ_AND) continue;
    vFoBeg[vFan0[id] + 1]++;
    vFoBeg[vFan1[id] + 1]++;
  }
  for (int id = 0; id < nObjs; id++) vFoBeg[id + 1] += vFoBeg[id];
  vFoList.resize(vFoBeg[nObjs]);
  std::vector<int> vPos(vFoBeg.begin(), vFoBeg.end() - 1);
  for (int id = 0; id < nObjs; id++) {
    if (vType[id] != LSV_OBJ_AND) continue;
    vFoList[vPos[vFan0[id]]++] = id;
    vFoList[vPos[vFan1[id]]++] = id;
  }

  // Topological order by an iterative depth-first search.  If the ids are
  // already topological (the case after "strash"), the rank follows the ids.
  std::vector<unsigned char> vState(nObjs, 0);  // 0 new, 1 on the stack, 2 done
  std::vector<int> vStack;
  for (int id = 0; id < nObjs; id++) {
    if (vType[id] != LSV_OBJ_AND || vState[id]) continue;
    vStack.push_back(id);
    while (!vStack.empty()) {
      int x = vStack.back();
      if (vState[x] == 2) {
        vStack.pop_back();
      } else if (vState[x] == 1) {
        vState[x] = 2;
        vRank[x] = (int)vOrder.size();
        vOrder.push_back(x);
        vStack.pop_back();
      } else {
        vState[x] = 1;
        int a = vFan0[x], b = vFan1[x];
        if (vType[b] == LSV_OBJ_AND && vState[b] == 0) vStack.push_back(b);
        if (vType[a] == LSV_OBJ_AND && vState[a] == 0) vStack.push_back(a);
      }
    }
  }
  return true;
}

//----------------------------------------------------------------------------
// Search for the regions of maximum size
//----------------------------------------------------------------------------

struct Lsv_TmpCut_t {
  int n;
  int leaf[LSV_KL_MAX_K];
  uint64_t sign;
};

// The irredundant cuts of every AND node and what the search derives from
// them.  They are computed once and then shared by the search threads.
struct Lsv_KlCuts_t {
  std::vector<int> vCutBeg, vCutNum;  // per object; the cuts of the AND nodes by rank
  std::vector<int> vCutLeaf;          // K ids per cut, ascending
  std::vector<unsigned char> vCutSize;
  std::vector<uint64_t> vCutSign;     // bit (id % 64) for every leaf
  std::vector<int> vCutRoot;          // the node of every cut
  std::vector<int> vCutCone;          // the size of its cone (only if L >= 2)
  std::vector<int> vPmax;             // [r]: largest cone of a cut with root rank < r
  std::vector<std::vector<int> > vFresh;  // [d]: cuts with d leaves, largest cone first
  // The largest cone of a cut with a given set of leaves, in a hash table
  // indexed by the XOR of Lsv_KlLeafHash() over the leaves.  Two sets with the
  // same hash share an entry, which then holds the larger cone: an upper bound
  // for both.  Key 0 marks an empty entry.
  std::vector<uint64_t> vSetKey;
  std::vector<int> vSetCone;
};

static inline uint64_t Lsv_KlLeafHash(int id) {
  uint64_t x = (uint64_t)id + 0x9E3779B97F4A7C15ULL;
  x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
  return x ^ (x >> 31);
}

// The search for the regions of maximum size.  Every cut c of a node r is a
// unit of work: the regions whose root of highest rank is r and whose cut
// for r is c.  The units are independent, except that they share the largest
// size of a region found so far, which every unit uses for pruning.
class Lsv_KlSearch_t : private Lsv_KlNtkRef_t {
 public:
  Lsv_KlSearch_t(const Lsv_KlNtk_t& ntk, Lsv_KlCuts_t& cuts, std::atomic<int>& best, int k,
                 int l, bool fLit);
  // Called for one instance before the others are used.
  void ComputeCuts();
  void Prepare();
  // Works on the units [0, nUnits) until none is left.
  void Run(std::atomic<long long>* pNext, long long nUnits);

  // the regions of size localBest found by this instance: their units, and
  // for each m, n, the m exits and the n leaves
  int localBest;
  std::vector<long long> vRegUnit;
  std::vector<size_t> vRegPos;
  std::vector<int> vRegs;

 private:
  void SearchFrom(int ci);
  bool TryAdd(int root, const int* pLeaves, int nLeaves, int* pnNewLeaves);
  void Undo(int nS, int nU, int nV);
  bool LeavesIrredundant();
  void CollectSharing(int rho, int lo, int b, uint64_t signU, std::vector<int>& vCand);
  void Extend(int rho);
  bool NoPathBetweenLeaves();
  void Record();
  int MaxConeWithin(const int* pX, int nX) const;

  const int K;  // maximum number of leaves
  const int L;  // maximum number of roots
  const bool fLiteral;  // the literal reading of the interior, see LSV_KL_LITERAL_INTERIOR
  std::atomic<int>& best;  // the largest size of a region found by any instance
  long long unit;          // the current unit

  // the shared cuts (written by ComputeCuts and Prepare only)
  std::vector<int>& vCutBeg;
  std::vector<int>& vCutNum;
  std::vector<int>& vCutLeaf;
  std::vector<unsigned char>& vCutSize;
  std::vector<uint64_t>& vCutSign;
  std::vector<int>& vCutRoot;
  std::vector<int>& vCutCone;
  std::vector<int>& vPmax;
  std::vector<std::vector<int> >& vFresh;
  std::vector<uint64_t>& vSetKey;
  std::vector<int>& vSetCone;

  // current partial region
  std::vector<unsigned char> vInS, vIsLeaf, vIsRoot;
  std::vector<int> vCntIn;            // number of fanouts inside S
  std::vector<int> vStS, vStU, vStV;  // nodes, leaves, roots in order of insertion
  std::vector<int> vVisMark, vCutMark, vBfsMark;
  int visStamp, cutStamp, bfsStamp;
  std::vector<int> vTmpStack, vTmpNodes, vBfsQueue;
  std::vector<std::vector<int> > vScratchExit, vScratchCand;  // per depth
};

Lsv_KlSearch_t::Lsv_KlSearch_t(const Lsv_KlNtk_t& ntk, Lsv_KlCuts_t& cuts, std::atomic<int>& b,
                               int k, int l, bool fLit)
    : Lsv_KlNtkRef_t(ntk), localBest(0), K(k), L(l), fLiteral(fLit), best(b), unit(0),
      vCutBeg(cuts.vCutBeg), vCutNum(cuts.vCutNum), vCutLeaf(cuts.vCutLeaf),
      vCutSize(cuts.vCutSize), vCutSign(cuts.vCutSign), vCutRoot(cuts.vCutRoot),
      vCutCone(cuts.vCutCone), vPmax(cuts.vPmax), vFresh(cuts.vFresh), vSetKey(cuts.vSetKey),
      vSetCone(cuts.vSetCone) {
  vInS.assign(nObjs, 0);
  vIsLeaf.assign(nObjs, 0);
  vIsRoot.assign(nObjs, 0);
  vCntIn.assign(nObjs, 0);
  vVisMark.assign(nObjs, 0);
  vCutMark.assign(nObjs, 0);
  vBfsMark.assign(nObjs, 0);
  visStamp = cutStamp = bfsStamp = 0;
  vScratchExit.assign(L + 1, std::vector<int>());
  vScratchCand.assign(L + 1, std::vector<int>());
}

// ---- cut enumeration (as in PA1) ----

// Stores the union of two sorted leaf sets in pOut; fails if it has more than
// k leaves.
static inline bool Lsv_KlCutMerge(const Lsv_TmpCut_t& a, const Lsv_TmpCut_t& b, int k,
                                  Lsv_TmpCut_t* pOut) {
  if (__builtin_popcountll(a.sign | b.sign) > k) return false;
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    int id;
    if (j == b.n || (i < a.n && a.leaf[i] < b.leaf[j]))
      id = a.leaf[i++];
    else if (i == a.n || b.leaf[j] < a.leaf[i])
      id = b.leaf[j++];
    else
      id = a.leaf[i++], j++;
    if (n == k) return false;
    pOut->leaf[n++] = id;
  }
  pOut->n = n;
  pOut->sign = a.sign | b.sign;
  return true;
}

// Returns true if every leaf of a is a leaf of b.
static inline bool Lsv_KlCutIsSubset(const Lsv_TmpCut_t& a, const Lsv_TmpCut_t& b) {
  if (a.n > b.n || (a.sign & ~b.sign)) return false;
  int j = 0;
  for (int i = 0; i < a.n; i++) {
    while (j < b.n && b.leaf[j] < a.leaf[i]) j++;
    if (j == b.n || b.leaf[j] != a.leaf[i]) return false;
    j++;
  }
  return true;
}

// Adds cut to vCuts unless a cut that is already there is a subset of it, and
// drops the cuts that it is a subset of.
static void Lsv_KlCutSetAdd(std::vector<Lsv_TmpCut_t>& vCuts, const Lsv_TmpCut_t& cut) {
  for (size_t i = 0; i < vCuts.size(); i++)
    if (Lsv_KlCutIsSubset(vCuts[i], cut)) return;
  size_t nKept = 0;
  for (size_t i = 0; i < vCuts.size(); i++)
    if (!Lsv_KlCutIsSubset(cut, vCuts[i])) vCuts[nKept++] = vCuts[i];
  vCuts.resize(nKept);
  vCuts.push_back(cut);
}

static bool Lsv_KlCutSizeLess(const Lsv_TmpCut_t& a, const Lsv_TmpCut_t& b) { return a.n < b.n; }

// Computes the irredundant k-feasible cuts of every AND node: the unions of a
// cut of each fanin (including the trivial cuts of the fanins) that are not a
// superset of another such union.  These are exactly the leaf sets with at
// most k nodes that cut the node off from the PIs and have no redundant leaf.
void Lsv_KlSearch_t::ComputeCuts() {
  vCutBeg.assign(nObjs, 0);
  vCutNum.assign(nObjs, 0);
  std::vector<Lsv_TmpCut_t> vCur, vList[2];
  for (size_t o = 0; o < vOrder.size(); o++) {
    int x = vOrder[o];
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[x] : vFan0[x];
      std::vector<Lsv_TmpCut_t>& vl = vList[e];
      vl.resize(vCutNum[f] + 1);
      for (int c = 0; c < vCutNum[f]; c++) {
        int ci = vCutBeg[f] + c;
        vl[c].n = vCutSize[ci];
        vl[c].sign = vCutSign[ci];
        for (int i = 0; i < vl[c].n; i++) vl[c].leaf[i] = vCutLeaf[(size_t)ci * K + i];
      }
      Lsv_TmpCut_t& triv = vl[vCutNum[f]];
      triv.n = 1;
      triv.leaf[0] = f;
      triv.sign = (uint64_t)1 << (f & 63);
    }
    vCur.clear();
    Lsv_TmpCut_t merged;
    for (size_t i = 0; i < vList[0].size(); i++)
      for (size_t j = 0; j < vList[1].size(); j++)
        if (Lsv_KlCutMerge(vList[0][i], vList[1][j], K, &merged)) Lsv_KlCutSetAdd(vCur, merged);
    std::stable_sort(vCur.begin(), vCur.end(), Lsv_KlCutSizeLess);
    vCutBeg[x] = (int)vCutSize.size();
    vCutNum[x] = (int)vCur.size();
    for (size_t c = 0; c < vCur.size(); c++) {
      vCutSize.push_back((unsigned char)vCur[c].n);
      vCutSign.push_back(vCur[c].sign);
      for (int i = 0; i < K; i++) vCutLeaf.push_back(i < vCur[c].n ? vCur[c].leaf[i] : -1);
    }
  }
}

// Adds the pair (root, cut) to the partial region: the leaves of the cut join
// U, the nodes between the root and the cut join S, and the root joins V.
// Fails without changing anything if the result would have more than K leaves
// or a node that is both a leaf and inside the region.
bool Lsv_KlSearch_t::TryAdd(int root, const int* pLeaves, int nLeaves, int* pnNewLeaves) {
  int newLeaf[LSV_KL_MAX_K], nNew = 0;
  for (int i = 0; i < nLeaves; i++) {
    int c = pLeaves[i];
    if (vIsLeaf[c]) continue;
    if (vInS[c]) return false;
    newLeaf[nNew++] = c;
  }
  if ((int)vStU.size() + nNew > K) return false;
  ++cutStamp;
  for (int i = 0; i < nLeaves; i++) vCutMark[pLeaves[i]] = cutStamp;
  ++visStamp;
  vTmpStack.clear();
  vTmpNodes.clear();
  vTmpStack.push_back(root);
  vVisMark[root] = visStamp;
  while (!vTmpStack.empty()) {
    int x = vTmpStack.back();
    vTmpStack.pop_back();
    if (!vInS[x]) vTmpNodes.push_back(x);
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[x] : vFan0[x];
      if (vVisMark[f] == visStamp) continue;
      vVisMark[f] = visStamp;
      if (vCutMark[f] == cutStamp) continue;
      if (vIsLeaf[f]) return false;  // a leaf of the region inside the new cone
      assert(vType[f] == LSV_OBJ_AND);
      vTmpStack.push_back(f);
    }
  }
  for (int i = 0; i < nNew; i++) {
    vIsLeaf[newLeaf[i]] = 1;
    vStU.push_back(newLeaf[i]);
  }
  for (size_t i = 0; i < vTmpNodes.size(); i++) {
    int x = vTmpNodes[i];
    vInS[x] = 1;
    vStS.push_back(x);
    vCntIn[vFan0[x]]++;
    vCntIn[vFan1[x]]++;
  }
  vIsRoot[root] = 1;
  vStV.push_back(root);
  *pnNewLeaves = nNew;
  return true;
}

void Lsv_KlSearch_t::Undo(int nS, int nU, int nV) {
  while ((int)vStS.size() > nS) {
    int x = vStS.back();
    vStS.pop_back();
    vInS[x] = 0;
    vCntIn[vFan0[x]]--;
    vCntIn[vFan1[x]]--;
  }
  while ((int)vStU.size() > nU) {
    vIsLeaf[vStU.back()] = 0;
    vStU.pop_back();
  }
  while ((int)vStV.size() > nV) {
    vIsRoot[vStV.back()] = 0;
    vStV.pop_back();
  }
}

// (K3) for the current leaves: a leaf is redundant iff the other leaves cut it
// off from the PIs, i.e. iff one of its irredundant cuts consists of leaves.
bool Lsv_KlSearch_t::LeavesIrredundant() {
  int nU = (int)vStU.size();
  uint64_t signU = 0;
  for (int i = 0; i < nU; i++) signU |= (uint64_t)1 << (vStU[i] & 63);
  for (int i = 0; i < nU; i++) {
    int u = vStU[i];
    int end = vCutBeg[u] + vCutNum[u];
    for (int ci = vCutBeg[u]; ci < end; ci++) {
      int n = vCutSize[ci];
      if (n >= nU) break;  // the cuts are sorted by size
      if (vCutSign[ci] & ~signU) continue;
      const int* pLeaves = &vCutLeaf[(size_t)ci * K];
      int j = 0;
      while (j < n && vIsLeaf[pLeaves[j]]) j++;
      if (j == n) return false;
    }
  }
  return true;
}

// Collects the cuts (of nodes with a rank in (lo, rho) outside of S) that have
// a leaf in U and at most b leaves outside of U.  If r has such a cut and u is
// one of its leaves in U, every node on a path from r to u inside the cone has
// such a cut as well, so these nodes are found by walking up from U.
void Lsv_KlSearch_t::CollectSharing(int rho, int lo, int b, uint64_t signU,
                                 std::vector<int>& vCand) {
  vCand.clear();
  vBfsQueue.clear();
  ++bfsStamp;
  for (size_t i = 0; i < vStU.size(); i++) {
    int u = vStU[i];
    for (int e = vFoBeg[u]; e < vFoBeg[u + 1]; e++) {
      int f = vFoList[e];
      if (vRank[f] >= rho || vBfsMark[f] == bfsStamp) continue;
      vBfsMark[f] = bfsStamp;
      vBfsQueue.push_back(f);
    }
  }
  for (size_t h = 0; h < vBfsQueue.size(); h++) {
    int v = vBfsQueue[h];
    if (vIsLeaf[v]) continue;
    bool fWanted = !vInS[v] && vRank[v] > lo;
    bool fAny = false;
    int end = vCutBeg[v] + vCutNum[v];
    for (int ci = vCutBeg[v]; ci < end; ci++) {
      uint64_t s = vCutSign[ci];
      if (!(s & signU) || __builtin_popcountll(s & ~signU) > b) continue;
      const int* pLeaves = &vCutLeaf[(size_t)ci * K];
      int n = vCutSize[ci], nIn = 0, nOut = 0;
      for (int j = 0; j < n; j++) {
        int c = pLeaves[j];
        if (vIsLeaf[c])
          nIn++;
        else if (vInS[c])
          nOut = b + 1;
        else
          nOut++;
      }
      if (nIn == 0 || nOut > b) continue;
      fAny = true;
      if (!fWanted) break;
      vCand.push_back(ci);
    }
    if (!fAny) continue;
    for (int e = vFoBeg[v]; e < vFoBeg[v + 1]; e++) {
      int f = vFoList[e];
      if (vRank[f] >= rho || vBfsMark[f] == bfsStamp) continue;
      vBfsMark[f] = bfsStamp;
      vBfsQueue.push_back(f);
    }
  }
}

// For the literal reading of the interior.  A node on a path from a root to a
// leaf that passes another leaf u is outside of S, but would be interior: the
// cut then violates (K4) because the node next to u on the path (a fanin of u
// outside of S and U) has the leaf u as a fanout.  Returns true if there is no
// such path: no fanin of a leaf outside of S and U has a leaf in its
// transitive fanin.
bool Lsv_KlSearch_t::NoPathBetweenLeaves() {
  ++visStamp;
  for (size_t i = 0; i < vStU.size(); i++) {
    int u = vStU[i];
    if (vType[u] != LSV_OBJ_AND) continue;
    for (int e = 0; e < 2; e++) {
      int z = e ? vFan1[u] : vFan0[u];
      if (vInS[z] || vIsLeaf[z] || vVisMark[z] == visStamp) continue;
      // nodes visited before have no leaf in their transitive fanin
      vVisMark[z] = visStamp;
      vTmpStack.clear();
      vTmpStack.push_back(z);
      while (!vTmpStack.empty()) {
        int x = vTmpStack.back();
        vTmpStack.pop_back();
        if (vType[x] != LSV_OBJ_AND) continue;
        for (int f = 0; f < 2; f++) {
          int y = f ? vFan1[x] : vFan0[x];
          if (vIsLeaf[y] || vInS[y]) return false;  // the nodes of S lead to leaves
          if (vVisMark[y] == visStamp) continue;
          vVisMark[y] = visStamp;
          vTmpStack.push_back(y);
        }
      }
    }
  }
  return true;
}

void Lsv_KlSearch_t::Record() {
  int size = (int)vStS.size();
  if (size < best || size < localBest) return;
  if (fLiteral && !NoPathBetweenLeaves()) return;
  int b = best;
  while (size > b && !best.compare_exchange_weak(b, size)) {
  }
  if (size > localBest) {
    localBest = size;
    vRegUnit.clear();
    vRegPos.clear();
    vRegs.clear();
  }
  vRegUnit.push_back(unit);
  vRegPos.push_back(vRegs.size());
  vRegs.push_back((int)vStV.size());
  vRegs.push_back((int)vStU.size());
  vRegs.insert(vRegs.end(), vStV.begin(), vStV.end());
  vRegs.insert(vRegs.end(), vStU.begin(), vStU.end());
}

// Returns an upper bound on the cone of a cut whose leaves are all in pX: the
// largest cone of a cut with a set of at least two of these leaves (an AND
// node of a structurally hashed AIG has no cut with one leaf).
int Lsv_KlSearch_t::MaxConeWithin(const int* pX, int nX) const {
  uint64_t aHash[LSV_KL_MAX_K], aKey[1 << LSV_KL_MAX_K];
  for (int i = 0; i < nX; i++) aHash[i] = Lsv_KlLeafHash(pX[i]);
  const size_t mask = vSetKey.size() - 1;
  int res = 0;
  aKey[0] = 0;
  for (int s = 1; s < (1 << nX); s++) {
    aKey[s] = aKey[s & (s - 1)] ^ aHash[__builtin_ctz(s)];
    if (!(s & (s - 1))) continue;  // a single leaf
    uint64_t key = aKey[s] ? aKey[s] : 1;
    size_t h = (size_t)(key * 0x9E3779B97F4A7C15ULL >> 20) & mask;
    while (vSetKey[h] != 0 && vSetKey[h] != key) h = (h + 1) & mask;
    if (vSetKey[h] == key) res = std::max(res, vSetCone[h]);
  }
  return res;
}

// The partial region consists of the pairs added so far; rho is the rank of
// the root added last, and every root added from now on has a smaller rank.
void Lsv_KlSearch_t::Extend(int rho) {
  const int nS = (int)vStS.size(), nU = (int)vStU.size(), nV = (int)vStV.size();
  const int q = L - nV;                         // roots that may still be added
  int capOne = q > 0 ? vPmax[rho] : 0;          // nodes one more root can add
  // Without new leaves, every cut added from now on is a cut within U.
  if (q > 0 && nU == K) capOne = std::min(capOne, MaxConeWithin(vStU.data(), nU));
  const long long cap = (long long)q * capOne;  // nodes that can still be added

  // The nodes of S that are not roots but have a fanout outside of S.  Such a
  // node x must become a root, unless all these fanouts join S later.  The
  // latter is impossible if x drives a CO, or if one of these fanouts is a
  // leaf or lies above rho (the cones added later lie below rho).
  std::vector<int>& vExits = vScratchExit[nV];
  vExits.clear();
  int nMust = 0, lo = -1;
  for (int i = 0; i < nS; i++) {
    int x = vStS[i];
    if (vIsRoot[x]) continue;
    int nOut = FanoutNum(x) - vCntIn[x];
    if (nOut == 0 && vCoNum[x] == 0) continue;
    if (vRank[x] > rho) return;  // x can neither become a root nor be repaired
    bool fMust = vCoNum[x] > 0 || nOut > cap;
    for (int e = vFoBeg[x]; !fMust && e < vFoBeg[x + 1]; e++) {
      int f = vFoList[e];
      if (!vInS[f] && (vRank[f] > rho || vIsLeaf[f])) fMust = true;
    }
    if (fMust) {
      nMust++;
      if (vRank[x] > lo) lo = vRank[x];
    }
    vExits.push_back(x);
  }
  if (nV + nMust > L) return;
  if (vExits.empty()) Record();
  if (q == 0) return;
  if (nV + nMust == L && (int)vExits.size() > nMust) return;
  if (nS + cap < best) return;

  // The next root has a rank of at least lo, the largest rank of a node that
  // must still become a root.  First case: the next root is already in S.
  for (size_t i = 0; i < vExits.size(); i++) {
    int x = vExits[i];
    if (vRank[x] < lo) continue;
    vIsRoot[x] = 1;
    vStV.push_back(x);
    Extend(vRank[x]);
    vStV.pop_back();
    vIsRoot[x] = 0;
  }
  if (nV + nMust == L) return;

  // Second case: the next root is outside of S and comes with one of its cuts.
  const int b = K - nU;
  uint64_t signU = 0;
  for (int i = 0; i < nU; i++) signU |= (uint64_t)1 << (vStU[i] & 63);
  int nNew;
  // (a) cuts that share a leaf with U
  std::vector<int>& vCand = vScratchCand[nV];
  CollectSharing(rho, lo, b, signU, vCand);
  for (size_t i = 0; i < vCand.size(); i++) {
    int ci = vCand[i], r = vCutRoot[ci];
    if (nS + vCutCone[ci] + (long long)(q - 1) * vPmax[vRank[r]] < best) continue;
    if (!TryAdd(r, &vCutLeaf[(size_t)ci * K], vCutSize[ci], &nNew)) continue;
    if (nNew == 0 || LeavesIrredundant()) Extend(vRank[r]);
    Undo(nS, nU, nV);
  }
  // (b) cuts that share no leaf with U
  for (int d = 2; d <= b && d < (int)vFresh.size(); d++) {
    const std::vector<int>& vList = vFresh[d];
    for (size_t i = 0; i < vList.size(); i++) {
      int ci = vList[i], r = vCutRoot[ci];
      if (nS + vCutCone[ci] + (long long)(q - 1) * capOne < best) break;
      if (vRank[r] >= rho || vRank[r] <= lo || vInS[r] || vIsLeaf[r]) continue;
      const int* pLeaves = &vCutLeaf[(size_t)ci * K];
      if (vCutSign[ci] & signU) {
        int j = 0;
        while (j < d && !vIsLeaf[pLeaves[j]]) j++;
        if (j < d) continue;  // shares a leaf: handled in (a)
      }
      if (d == b && q > 1) {
        // the cut uses up the leaves: the roots after it add cuts within U and its leaves
        int aX[LSV_KL_MAX_K];
        for (int j = 0; j < nU; j++) aX[j] = vStU[j];
        for (int j = 0; j < d; j++) aX[nU + j] = pLeaves[j];
        if (nS + vCutCone[ci] + (long long)(q - 1) * MaxConeWithin(aX, K) < best) continue;
      }
      if (!TryAdd(r, pLeaves, d, &nNew)) continue;
      if (LeavesIrredundant()) Extend(vRank[r]);
      Undo(nS, nU, nV);
    }
  }
}

static bool Lsv_KlConeGreater(const std::pair<int, int>& a, const std::pair<int, int>& b) {
  return a.first > b.first;
}

// Computes the root and, if L >= 2, the cone of every cut and what is derived
// from them; the cones that are regions by themselves give a first lower
// bound on the maximum size.
void Lsv_KlSearch_t::Prepare() {
  size_t nCuts = vCutSize.size();
  vCutRoot.resize(nCuts);
  for (size_t o = 0; o < vOrder.size(); o++)
    for (int c = 0; c < vCutNum[vOrder[o]]; c++) vCutRoot[vCutBeg[vOrder[o]] + c] = vOrder[o];
  vPmax.assign(vOrder.size() + 1, 0);
  if (L < 2) return;
  int nNew;
  vCutCone.resize(nCuts);
  for (size_t o = 0; o < vOrder.size(); o++) {
    int x = vOrder[o], largest = 0;
    for (int c = 0; c < vCutNum[x]; c++) {
      int ci = vCutBeg[x] + c;
      TryAdd(x, &vCutLeaf[(size_t)ci * K], vCutSize[ci], &nNew);
      int size = (int)vStS.size();
      vCutCone[ci] = size;
      largest = std::max(largest, size);
      bool fClosed = true;
      for (int i = 0; fClosed && i < size; i++) {
        int y = vStS[i];
        if (y != x && (FanoutNum(y) != vCntIn[y] || vCoNum[y] > 0)) fClosed = false;
      }
      if (fClosed && size > best && (!fLiteral || NoPathBetweenLeaves())) best = size;
      Undo(0, 0, 0);
    }
    vPmax[o + 1] = std::max(vPmax[o], largest);
  }
  // the largest cone of a cut with each set of leaves
  size_t nSize = 2;
  while (nSize < 2 * nCuts) nSize *= 2;
  vSetKey.assign(nSize, 0);
  vSetCone.assign(nSize, 0);
  for (size_t ci = 0; ci < nCuts; ci++) {
    uint64_t key = 0;
    for (int i = 0; i < vCutSize[ci]; i++) key ^= Lsv_KlLeafHash(vCutLeaf[ci * K + i]);
    if (key == 0) key = 1;
    size_t h = (size_t)(key * 0x9E3779B97F4A7C15ULL >> 20) & (nSize - 1);
    while (vSetKey[h] != 0 && vSetKey[h] != key) h = (h + 1) & (nSize - 1);
    vSetKey[h] = key;
    vSetCone[h] = std::max(vSetCone[h], vCutCone[ci]);
  }
  // cuts that can be added without sharing a leaf, by decreasing cone size
  vFresh.assign(std::max(K - 1, 0), std::vector<int>());
  std::vector<std::pair<int, int> > vTmp;
  for (int d = 2; d + 2 <= K; d++) {
    vTmp.clear();
    for (size_t ci = 0; ci < nCuts; ci++)
      if (vCutSize[ci] == d) vTmp.push_back(std::make_pair(vCutCone[ci], (int)ci));
    std::stable_sort(vTmp.begin(), vTmp.end(), Lsv_KlConeGreater);
    vFresh[d].resize(vTmp.size());
    for (size_t i = 0; i < vTmp.size(); i++) vFresh[d][i] = vTmp[i].second;
  }
}

// The regions whose root of highest rank is the node r of cut ci, and whose
// cut for r is ci.
void Lsv_KlSearch_t::SearchFrom(int ci) {
  int x = vCutRoot[ci], o = vRank[x], nNew;
  if (L >= 2 && vCutCone[ci] + (long long)(L - 1) * vPmax[o] < best) return;
  unit = ci;
  TryAdd(x, &vCutLeaf[(size_t)ci * K], vCutSize[ci], &nNew);
  Extend(o);
  Undo(0, 0, 0);
}

void Lsv_KlSearch_t::Run(std::atomic<long long>* pNext, long long nUnits) {
  while (true) {
    long long ci = pNext->fetch_add(1);
    if (ci >= nUnits) break;
    SearchFrom((int)ci);
  }
}

// The number of threads for nItems independent items of work.
static int Lsv_KlThreadNum(int fTest, long long nItems) {
  int nThreads = 1;
#ifdef LSV_KL_USE_THREADS
  if (!(fTest & 16)) {  // (16: testing, no threads)
    long nProcs = sysconf(_SC_NPROCESSORS_ONLN);
    if (nProcs > LSV_KL_MAX_THREADS) nProcs = LSV_KL_MAX_THREADS;
    if (nProcs > nItems) nProcs = (long)nItems;
    if (nProcs > 1) nThreads = (int)nProcs;
  }
#endif
  return nThreads;
}

#ifdef LSV_KL_USE_THREADS
struct Lsv_KlSearchJob_t {
  Lsv_KlSearch_t* pSearch;
  std::atomic<long long>* pNext;
  long long nUnits;
};

void* Lsv_KlSearchThread(void* pArg) {
  Lsv_KlSearchJob_t* p = (Lsv_KlSearchJob_t*)pArg;
  p->pSearch->Run(p->pNext, p->nUnits);
  return NULL;
}
#endif

// Finds the regions of maximum size; vRegs gets m, n, the m exits and the n
// leaves of each, in the order of a search with one thread.  Returns the
// maximum size (0 if there is no region).
int Lsv_KlFindRegions(const Lsv_KlNtk_t& ntk, int k, int l, bool fLiteral, int fVerbose, int fTest,
                      std::vector<int>& vRegs, long long* pnRegs) {
  double clk = Lsv_KlNow();
  Lsv_KlCuts_t cuts;
  std::atomic<int> best(0);
  std::vector<Lsv_KlSearch_t*> vSearch;
  vSearch.push_back(new Lsv_KlSearch_t(ntk, cuts, best, k, l, fLiteral));
  vSearch[0]->ComputeCuts();
  vSearch[0]->Prepare();
  double clkCuts = Lsv_KlNow();
  long long nUnits = (long long)cuts.vCutSize.size();
  std::atomic<long long> next(0);
  int nThreads = Lsv_KlThreadNum(fTest, (fTest & 256) ? nUnits : nUnits / 64);
  for (int i = 1; i < nThreads; i++)
    vSearch.push_back(new Lsv_KlSearch_t(ntk, cuts, best, k, l, fLiteral));
#ifdef LSV_KL_USE_THREADS
  std::vector<Lsv_KlSearchJob_t> vJobs(nThreads);
  std::vector<pthread_t> vThreads(nThreads);
  std::vector<char> vStarted(nThreads, 0);
  for (int i = 1; i < nThreads; i++) {
    vJobs[i].pSearch = vSearch[i], vJobs[i].pNext = &next, vJobs[i].nUnits = nUnits;
    vStarted[i] = pthread_create(&vThreads[i], NULL, Lsv_KlSearchThread, &vJobs[i]) == 0;
  }
#endif
  vSearch[0]->Run(&next, nUnits);
#ifdef LSV_KL_USE_THREADS
  for (int i = 1; i < nThreads; i++)
    if (vStarted[i]) pthread_join(vThreads[i], NULL);
#endif
  // Each unit is done by one instance, which records its regions in the order
  // of the search, so sorting by unit gives the order of a single thread.
  int maxSize = best;
  std::vector<std::pair<long long, std::pair<int, int> > > vAll;  // unit, instance, index
  for (int i = 0; i < nThreads; i++) {
    if (vSearch[i]->localBest != maxSize) continue;
    for (size_t j = 0; j < vSearch[i]->vRegUnit.size(); j++)
      vAll.push_back(std::make_pair(vSearch[i]->vRegUnit[j], std::make_pair(i, (int)j)));
  }
  std::sort(vAll.begin(), vAll.end());
  vRegs.clear();
  for (size_t a = 0; a < vAll.size(); a++) {
    const Lsv_KlSearch_t* p = vSearch[vAll[a].second.first];
    const int* pReg = &p->vRegs[p->vRegPos[vAll[a].second.second]];
    vRegs.insert(vRegs.end(), pReg, pReg + 2 + pReg[0] + pReg[1]);
  }
  *pnRegs = (long long)vAll.size();
  if (fVerbose)
    fprintf(stderr, "ands = %d  cuts = %lld  max size = %d  regions = %lld  (cuts %.2f s, search %.2f s, %d threads)\n",
            (int)ntk.vOrder.size(), nUnits, maxSize, *pnRegs, clkCuts - clk, Lsv_KlNow() - clkCuts,
            nThreads);
  for (size_t i = 0; i < vSearch.size(); i++) delete vSearch[i];
  return maxSize;
}

//----------------------------------------------------------------------------
// Flexibility
//----------------------------------------------------------------------------
//
// For a region with exits R (the roots) and leaves U, the root value c is
// missing in A(u) iff some PI assignment produces the leaf value u and changes
// a CO when the roots are forced to c ("c hits u").  For every u the original
// root value is in A(u), and the other root values are settled by the cheapest
// method that works:
//   1. Simulation of PI assignments shows that c hits u.  The assignments are
//      random patterns shared by all regions, patterns that settled a hard
//      question of an earlier region, and patterns around an assignment that
//      is known to produce u.
//   2. Unit propagation of U = u on the AIG shows that u is never produced (so
//      that A(u) is everything), or that forcing the roots to c is blocked
//      before it reaches a CO (so that c is in A(u)).
//   3. SAT decides the rest: a small solver for "is u produced at all", and a
//      solver that holds the original logic and a copy of the transitive
//      fanout of the roots.  Questions that take many conflicts are postponed;
//      in a second pass they are solved one by one with Kissat.
// Both passes and the output run on several threads.  If the time limit is
// reached, the questions that are still open are given up: a leaf value that
// is not known to be produced is treated as never produced, and a root value
// for which no PI assignment was found that hits u is reported as allowed.
// A warning on stderr tells how many questions were given up.

static inline uint64_t Lsv_KlRandom(uint64_t* pState) {
  uint64_t x = *pState;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  return *pState = x;
}

// Simulates the AND nodes for the words [w0, w0 + nw) of pSim, which holds
// nStride words per object; the words of the CIs must be set.
static void Lsv_KlSimulateNtk(const Lsv_KlNtk_t& ntk, uint64_t* pSim, int nStride, int w0, int nw) {
  for (size_t o = 0; o < ntk.vOrder.size(); o++) {
    int x = ntk.vOrder[o];
    const uint64_t* a = pSim + (size_t)ntk.vFan0[x] * nStride + w0;
    const uint64_t* b = pSim + (size_t)ntk.vFan1[x] * nStride + w0;
    uint64_t ia = (ntk.vCompl[x] & 1) ? ~(uint64_t)0 : 0;
    uint64_t ib = (ntk.vCompl[x] >> 1) ? ~(uint64_t)0 : 0;
    uint64_t* p = pSim + (size_t)x * nStride + w0;
    for (int w = 0; w < nw; w++) p[w] = (a[w] ^ ia) & (b[w] ^ ib);
  }
}

struct Lsv_KlMutex_t {
#ifdef LSV_KL_USE_THREADS
  Lsv_KlMutex_t() { pthread_mutex_init(&mutex, NULL); }
  ~Lsv_KlMutex_t() { pthread_mutex_destroy(&mutex); }
  void Lock() { pthread_mutex_lock(&mutex); }
  void Unlock() { pthread_mutex_unlock(&mutex); }
  pthread_mutex_t mutex;
#else
  void Lock() {}
  void Unlock() {}
#endif
};

// A leaf value of a region with questions that are left for the second pass.
struct Lsv_KlTask_t {
  long long reg;
  int u;
  int origC, seen;     // what the first pass found out about u
  uint64_t bad, good;
};

// What the threads share.
struct Lsv_KlShared_t {
  const Lsv_KlNtk_t* pNtk;
  int L;         // maximum number of roots
  int fVerbose;
  int fTest;     // switches off parts of the computation, see the command usage
  const std::vector<int>* pRegs;  // m, n, exits and leaves of every region
  std::vector<size_t> vRegPos;    // where each region starts in pRegs
  long long nRegs;
  std::vector<uint64_t> vSim;     // LSV_KL_SIM_WORDS words of random patterns per object
  std::vector<size_t> vMaskPos;   // where the masks of each region start in vMasks
  std::vector<uint64_t> vMasks;   // A(u) for every leaf value u of every region
  std::vector<Lsv_KlTask_t> vTasks;
  Lsv_KlMutex_t lock;             // protects vTasks
  std::vector<std::string> vOut;  // the output lines of every region
  int phase;                      // 0: regions, 1: tasks, 2: output
  std::atomic<long long> next;    // the next region or task to work on
  double deadline;                // when the open questions are given up
  std::atomic<long long> nGivenUp;  // questions given up at the deadline
#ifdef LSV_KL_USE_KISSAT
  // This version of Kissat does not poll a termination callback, so a
  // watchdog thread stops the runs that are still going at the deadline.
  Lsv_KlMutex_t lockKissat;       // protects vKissat
  std::vector<kissat*> vKissat;   // the Kissat run of every worker, or NULL
  std::atomic<bool> fStopWatchdog;
#endif
};

#if defined(LSV_KL_USE_THREADS) && defined(LSV_KL_USE_KISSAT)
void* Lsv_KlWatchdog(void* pArg) {
  Lsv_KlShared_t* p = (Lsv_KlShared_t*)pArg;
  while (!p->fStopWatchdog) {
    if (Lsv_KlNow() > p->deadline) {
      p->lockKissat.Lock();
      for (size_t i = 0; i < p->vKissat.size(); i++)
        if (p->vKissat[i]) kissat_terminate(p->vKissat[i]);
      p->lockKissat.Unlock();
    }
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 50 * 1000 * 1000;
    nanosleep(&ts, NULL);
  }
  return NULL;
}
#endif

class Lsv_KlFlex_t : private Lsv_KlNtkRef_t {
 public:
  Lsv_KlFlex_t(Lsv_KlShared_t& shared, int workerId);
  // Works on the regions or tasks of the current phase until none is left.
  void Run();

  long long nLines, nSatCalls, nStatImp, nStatDie, nStatCone, nStatMiter, nStatHard, nStatPool;

 private:
  bool SetRegion(long long r, bool fFanout);
  void EndRegion();
  void RunRegion(long long r);
  void RunTask(const Lsv_KlTask_t& task);
  void CollectTfo();
  uint64_t Pending(int u) const {
    uint64_t settled = vBad[u] | vGood[u];
    if (vOrigC[u] >= 0) settled |= (uint64_t)1 << vOrigC[u];
    return full & ~settled;
  }
  void Close();
  // simulation
  void Simulate(const uint64_t* pSim, int nStride, int w0, int nw, bool fCollect);
  int PoolWords() const { return std::min(LSV_KL_POOL_WORDS, (nPoolPat + 63) / 64); }
  void PoolAdd(const uint64_t* pSim, int nStride, int w, int bit);
  bool FindPattern(int u);
  void SampleCone();
  void SampleModel();
  // unit propagation
  bool ImpAssign(int obj, int v);
  bool ImpPropagate(size_t head);
  void ImpUndo();
  bool Imply(int u);
  bool DiesOut(int c);
  // SAT
  void CollectCone();
  int LeavesProduced(int u, bool fHard);
  void MiterClause(lit* pBeg, lit* pEnd);
  void MiterAnd(int out, int in0, int c0, int in1, int c1);
  void BuildMiter();
  int MiterValue(int v) const {
    return vModel.empty() ? sat_solver_var_value(pSatMiter, v) : vModel[v];
  }
  uint64_t SimulateModel();
  int SolveHard(const std::vector<int>& vClauses, const lit* pAssump, int nAssump, int nVars,
                std::vector<unsigned char>& vModelOut);
  bool SolveLeafValue(int u, bool fHard);
  // output
  void PrintRegion(const uint64_t* pMasks);
  void PrintLine(const std::vector<int>& vRoots, const uint64_t* pMasks);

  Lsv_KlShared_t& sh;
  const Lsv_KlNtk_t& ntk;
  const int id;  // the number of this worker

  // the current region
  std::vector<int> vR, vU;
  const int* pRoots;   // the exits, ascending ids
  const int* pLeaves;  // ascending ids
  int m, n, nU;        // number of roots, of leaves, and of leaf values
  uint64_t full;       // mask with a bit for every root value
  uint64_t aPattern[LSV_KL_MAX_L];  // bit c: value of root j when the roots are c
  int stamp;
  std::vector<int> vRootIdx;        // index of a root, -1 for the other objects
  std::vector<int> vTfoMark, vPos;  // transitive fanout of the roots
  std::vector<int> vTfo, vDrivers;  // ... in topological order; drivers of the COs behind it
  // per leaf value u
  std::vector<uint64_t> vBad;       // root values that hit u
  std::vector<uint64_t> vGood;      // root values that are proven not to hit u
  std::vector<unsigned char> vSeen; // u is produced by a known PI assignment
  std::vector<int> vOrigC;          // original root values under u, or -1 if unknown
  std::vector<unsigned char> vDone; // nothing is left to do for u
  int nOpen;                        // number of leaf values that are not done

  // simulation
  std::vector<uint64_t> vBuf, vPat, vDiffW, vTmpSim, vPool;
  std::vector<unsigned char> vHasDiff, vFixed;
  std::vector<std::pair<int, int> > vUseful;
  int nPoolPat;
  uint64_t random;

  // unit propagation on the AIG
  std::vector<unsigned char> vImpVal, vDieVal;
  std::vector<int> vImpTrail, vDieMark;
  std::vector<std::pair<int, int> > vDieHeap;
  int dieStamp;

  // SAT
  sat_solver* pSatCone;
  sat_solver* pSatMiter;
  bool fConeDone, fConeCnf, fMiterCnf;
  int nUndecided;                   // questions of this region that the solver gave up on
  std::vector<int> vConeMark, vCone, vVarCone, vConeCl;
  std::vector<int> vRelMark, vRel, vTfoRel, vVarOrig, vVarCopy, vVarDiff, vVarPath, vMiterCl;
  std::vector<unsigned char> vModel;
  std::vector<uint64_t> vWord;
  int muVar, pVar0, nConeVars, nMiterVars;

  std::vector<int> vStack, vTmp;
  std::string sOut;
};

Lsv_KlFlex_t::Lsv_KlFlex_t(Lsv_KlShared_t& shared, int workerId)
    : Lsv_KlNtkRef_t(*shared.pNtk), sh(shared), ntk(*shared.pNtk), id(workerId) {
  nLines = nSatCalls = nStatImp = nStatDie = nStatCone = nStatMiter = nStatHard = nStatPool = 0;
  stamp = dieStamp = 0;
  vRootIdx.assign(nObjs, -1);
  vTfoMark.assign(nObjs, 0);
  vPos.assign(nObjs, 0);
  vFixed.assign(nObjs, 0);
  vImpVal.assign(nObjs, 2);
  vDieVal.assign(nObjs, 0);
  vDieMark.assign(nObjs, 0);
  vConeMark.assign(nObjs, 0);
  vVarCone.assign(nObjs, -1);
  vRelMark.assign(nObjs, 0);
  vVarOrig.assign(nObjs, -1);
  vVarCopy.assign(nObjs, -1);
  vVarDiff.assign(nObjs, -1);
  vVarPath.assign(nObjs, -1);
  vWord.assign(nObjs, 0);
  nPoolPat = 0;
  random = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)(id + 1) * 0xD1B54A32D192ED03ULL);
  pSatCone = pSatMiter = NULL;
  fConeDone = fConeCnf = fMiterCnf = false;
  m = n = nU = 0;
}

// ---- simulation ----

// Collects the transitive fanout of the roots in topological order.  The
// fanouts of a root read its forced value, so the roots are not included.
void Lsv_KlFlex_t::CollectTfo() {
  vTfo.clear();
  vStack.clear();
  int lo = (int)vOrder.size(), hi = -1;
  for (int j = 0; j < m; j++) vStack.push_back(pRoots[j]);
  while (!vStack.empty()) {
    int x = vStack.back();
    vStack.pop_back();
    for (int e = vFoBeg[x]; e < vFoBeg[x + 1]; e++) {
      int f = vFoList[e];
      if (vRootIdx[f] >= 0 || vTfoMark[f] == stamp) continue;
      vTfoMark[f] = stamp;
      vTfo.push_back(f);
      vStack.push_back(f);
      lo = std::min(lo, vRank[f]);
      hi = std::max(hi, vRank[f]);
    }
  }
  if (!vTfo.empty() && (size_t)(hi - lo + 1) <= 8 * vTfo.size()) {
    size_t k = 0;
    for (int r = lo; r <= hi; r++)
      if (vTfoMark[vOrder[r]] == stamp) vTfo[k++] = vOrder[r];
  } else {
    const std::vector<int>& rank = vRank;
    std::sort(vTfo.begin(), vTfo.end(), [&rank](int a, int b) { return rank[a] < rank[b]; });
  }
  for (size_t i = 0; i < vTfo.size(); i++) vPos[vTfo[i]] = (int)i;
  vDrivers.clear();
  for (int j = 0; j < m; j++)
    if (vCoNum[pRoots[j]] > 0) vDrivers.push_back(pRoots[j]);
  for (size_t i = 0; i < vTfo.size(); i++)
    if (vCoNum[vTfo[i]] > 0) vDrivers.push_back(vTfo[i]);
}

// Marks the leaf values for which nothing is left to do: every root value
// other than the original one hits the leaf value or is proven not to.
void Lsv_KlFlex_t::Close() {
  for (int u = 0; u < nU; u++) {
    if (vDone[u] || vOrigC[u] < 0 || Pending(u)) continue;
    vDone[u] = 1;
    nOpen--;
  }
}

// Uses the patterns in the words [w0, w0 + nw) of pSim (nStride words per
// object): records the leaf values that occur together with the original root
// values, and for every way of complementing some roots, the leaf values under
// which a CO changes.  With fCollect, the patterns that settle something are
// added to the pool.
void Lsv_KlFlex_t::Simulate(const uint64_t* pSim, int nStride, int w0, int nw, bool fCollect) {
  vPat.resize((size_t)nU * nw);
  for (int u = 0; u < nU; u++) {
    uint64_t* pPat = &vPat[(size_t)u * nw];
    for (int w = 0; w < nw; w++) pPat[w] = ~(uint64_t)0;
    for (int i = 0; i < n; i++) {
      const uint64_t* s = pSim + (size_t)pLeaves[i] * nStride + w0;
      if ((u >> (n - 1 - i)) & 1)
        for (int w = 0; w < nw; w++) pPat[w] &= s[w];
      else
        for (int w = 0; w < nw; w++) pPat[w] &= ~s[w];
    }
    if (vSeen[u]) continue;
    for (int w = 0; w < nw; w++) {
      if (!pPat[w]) continue;
      int bit = __builtin_ctzll(pPat[w]), c = 0;
      for (int j = 0; j < m; j++)
        c = (c << 1) | (int)((pSim[(size_t)pRoots[j] * nStride + w0 + w] >> bit) & 1);
      assert(vOrigC[u] < 0 || vOrigC[u] == c);
      vSeen[u] = 1;
      vOrigC[u] = c;
      break;
    }
  }
  vBuf.resize(vTfo.size() * nw);
  vHasDiff.resize(vTfo.size());
  vDiffW.resize(nw);
  vUseful.clear();
  // f selects the roots to complement: root j iff bit (m - 1 - j) of f is set,
  // so that the roots get the value (original value ^ f).
  for (int f = 1; f < (1 << m); f++) {
    bool fNeeded = false;
    for (int u = 0; u < nU && !fNeeded; u++) {
      if (vDone[u] || !vSeen[u] || !((Pending(u) >> (vOrigC[u] ^ f)) & 1)) continue;
      const uint64_t* pPat = &vPat[(size_t)u * nw];
      for (int w = 0; w < nw && !fNeeded; w++) fNeeded = pPat[w] != 0;
    }
    if (!fNeeded) continue;
    bool fAll = false;  // a complemented root drives a CO: every pattern differs
    for (int j = 0; j < m; j++)
      if (((f >> (m - 1 - j)) & 1) && vCoNum[pRoots[j]] > 0) fAll = true;
    for (int w = 0; w < nw; w++) vDiffW[w] = fAll ? ~(uint64_t)0 : 0;
    for (size_t i = 0; !fAll && i < vTfo.size(); i++) {
      int t = vTfo[i];
      const uint64_t* p[2];
      uint64_t inv[2];
      bool fDiff = false;
      for (int e = 0; e < 2; e++) {
        int g = e ? vFan1[t] : vFan0[t];
        inv[e] = ((vCompl[t] >> e) & 1) ? ~(uint64_t)0 : 0;
        p[e] = pSim + (size_t)g * nStride + w0;
        int j = vRootIdx[g];
        if (j >= 0) {
          if ((f >> (m - 1 - j)) & 1) inv[e] = ~inv[e], fDiff = true;
        } else if (vTfoMark[g] == stamp && vHasDiff[vPos[g]]) {
          p[e] = &vBuf[(size_t)vPos[g] * nw];
          fDiff = true;
        }
      }
      vHasDiff[i] = 0;
      if (!fDiff) continue;
      const uint64_t* po = pSim + (size_t)t * nStride + w0;
      uint64_t* pb = &vBuf[i * nw];
      uint64_t any = 0;
      for (int w = 0; w < nw; w++) {
        pb[w] = (p[0][w] ^ inv[0]) & (p[1][w] ^ inv[1]);
        any |= pb[w] ^ po[w];
      }
      if (!any) continue;
      vHasDiff[i] = 1;
      if (vCoNum[t] > 0)
        for (int w = 0; w < nw; w++) vDiffW[w] |= pb[w] ^ po[w];
    }
    for (int u = 0; u < nU; u++) {
      if (!vSeen[u]) continue;
      int c = vOrigC[u] ^ f;
      if ((vBad[u] >> c) & 1) continue;
      const uint64_t* pPat = &vPat[(size_t)u * nw];
      for (int w = 0; w < nw; w++) {
        if (!(pPat[w] & vDiffW[w])) continue;
        assert(!((vGood[u] >> c) & 1));
        vBad[u] |= (uint64_t)1 << c;
        if (fCollect) vUseful.push_back(std::make_pair(w0 + w, __builtin_ctzll(pPat[w] & vDiffW[w])));
        break;
      }
    }
  }
  if (fCollect && !(sh.fTest & 32)) {
    std::sort(vUseful.begin(), vUseful.end());
    vUseful.erase(std::unique(vUseful.begin(), vUseful.end()), vUseful.end());
    for (size_t i = 0; i < vUseful.size() && i < 4; i++)
      PoolAdd(pSim, nStride, vUseful[i].first, vUseful[i].second);
  }
}

// Adds pattern number bit of word w of pSim to the pool of patterns that
// settled a hard question; they are tried on all regions that follow.
void Lsv_KlFlex_t::PoolAdd(const uint64_t* pSim, int nStride, int w, int bit) {
  if (vPool.empty()) vPool.assign((size_t)nObjs * LSV_KL_POOL_WORDS, 0);
  int pos = nPoolPat++ % (LSV_KL_POOL_WORDS * 64);
  int pw = pos / 64;
  uint64_t one = (uint64_t)1 << (pos % 64);
  for (size_t i = 0; i < vCis.size(); i++) {
    uint64_t& x = vPool[(size_t)vCis[i] * LSV_KL_POOL_WORDS + pw];
    if ((pSim[(size_t)vCis[i] * nStride + w] >> bit) & 1)
      x |= one;
    else
      x &= ~one;
  }
  Lsv_KlSimulateNtk(ntk, vPool.data(), LSV_KL_POOL_WORDS, pw, 1);
  nStatPool++;
}

// Looks for a shared pattern that produces the leaf value u and copies its CI
// values in the transitive fanin of the leaves to vFixed.
bool Lsv_KlFlex_t::FindPattern(int u) {
  if (sh.vSim.empty()) return false;
  const uint64_t* pSim = sh.vSim.data();
  for (int w = 0; w < LSV_KL_SIM_WORDS; w++) {
    uint64_t pat = ~(uint64_t)0;
    for (int i = 0; i < n && pat; i++) {
      uint64_t s = pSim[(size_t)pLeaves[i] * LSV_KL_SIM_WORDS + w];
      pat &= ((u >> (n - 1 - i)) & 1) ? s : ~s;
    }
    if (!pat) continue;
    int bit = __builtin_ctzll(pat);
    CollectCone();
    for (size_t i = 0; i < vCone.size(); i++)
      if (vType[vCone[i]] == LSV_OBJ_CI)
        vFixed[vCone[i]] = (unsigned char)((pSim[(size_t)vCone[i] * LSV_KL_SIM_WORDS + w] >> bit) & 1);
    return true;
  }
  return false;
}

// Simulates patterns that agree with vFixed on the CIs in the transitive fanin
// of the leaves and are random elsewhere: all of them produce the same leaf
// value.
void Lsv_KlFlex_t::SampleCone() {
  const int nw = LSV_KL_TMP_WORDS;
  if (vTmpSim.empty()) vTmpSim.assign((size_t)nObjs * nw, 0);
  uint64_t* pSim = vTmpSim.data();
  for (size_t i = 0; i < vCis.size(); i++) {
    uint64_t* p = pSim + (size_t)vCis[i] * nw;
    for (int w = 0; w < nw; w++)
      p[w] = vConeMark[vCis[i]] == stamp ? (vFixed[vCis[i]] ? ~(uint64_t)0 : 0) : Lsv_KlRandom(&random);
  }
  Lsv_KlSimulateNtk(ntk, pSim, nw, 0, nw);
  Simulate(pSim, nw, 0, nw, true);
}

// Simulates the satisfying assignment of the miter and patterns that differ
// from it in a few CIs, and adds the assignment to the pool.
void Lsv_KlFlex_t::SampleModel() {
  const int nw = LSV_KL_TMP_WORDS;
  if (vTmpSim.empty()) vTmpSim.assign((size_t)nObjs * nw, 0);
  uint64_t* pSim = vTmpSim.data();
  int nAnd = 1;  // each CI flips with probability 2^-nAnd: about two flips per pattern
  while (nAnd < 6 && ((size_t)2 << nAnd) < vCis.size()) nAnd++;
  for (size_t i = 0; i < vCis.size(); i++) {
    int ci = vCis[i];
    int v = vRelMark[ci] == stamp ? MiterValue(vVarOrig[ci]) : (int)(Lsv_KlRandom(&random) & 1);
    uint64_t* p = pSim + (size_t)ci * nw;
    for (int w = 0; w < nw; w++) {
      uint64_t flip = Lsv_KlRandom(&random);
      for (int k = 1; k < nAnd; k++) flip &= Lsv_KlRandom(&random);
      if (w == 0) flip &= ~(uint64_t)1;  // pattern 0 is the assignment itself
      p[w] = (v ? ~(uint64_t)0 : 0) ^ flip;
    }
  }
  Lsv_KlSimulateNtk(ntk, pSim, nw, 0, nw);
  PoolAdd(pSim, nw, 0, 0);
  Simulate(pSim, nw, 0, nw, true);
}

// ---- unit propagation on the AIG ----

// vImpVal holds 0, 1 or 2 (unknown) for every object.
inline bool Lsv_KlFlex_t::ImpAssign(int obj, int v) {
  if (vImpVal[obj] == v) return true;
  if (vImpVal[obj] != 2) return false;
  vImpVal[obj] = (unsigned char)v;
  vImpTrail.push_back(obj);
  return true;
}

// Propagates the assignments on the trail from position head on; returns
// false on a conflict.  This is unit propagation on the clauses of the AND
// gates, so every value it derives holds for all PI assignments that agree
// with the assumed values.
bool Lsv_KlFlex_t::ImpPropagate(size_t head) {
  for (; head < vImpTrail.size(); head++) {
    int x = vImpTrail[head];
    if (vType[x] == LSV_OBJ_AND) {
      int f0 = vFan0[x], f1 = vFan1[x], c0 = vCompl[x] & 1, c1 = vCompl[x] >> 1;
      if (vImpVal[x] == 1) {
        if (!ImpAssign(f0, 1 ^ c0) || !ImpAssign(f1, 1 ^ c1)) return false;
      } else {
        int l0 = vImpVal[f0] == 2 ? 2 : vImpVal[f0] ^ c0;
        int l1 = vImpVal[f1] == 2 ? 2 : vImpVal[f1] ^ c1;
        if (l0 == 1 && l1 == 1) return false;
        if (l0 == 1 && !ImpAssign(f1, c1)) return false;
        if (l1 == 1 && !ImpAssign(f0, c0)) return false;
      }
    }
    for (int e = vFoBeg[x]; e < vFoBeg[x + 1]; e++) {
      int g = vFoList[e];
      int g0 = vFan0[g], g1 = vFan1[g], c0 = vCompl[g] & 1, c1 = vCompl[g] >> 1;
      int l0 = vImpVal[g0] == 2 ? 2 : vImpVal[g0] ^ c0;
      int l1 = vImpVal[g1] == 2 ? 2 : vImpVal[g1] ^ c1;
      if (l0 == 0 || l1 == 0) {
        if (!ImpAssign(g, 0)) return false;
      } else if (l0 == 1 && l1 == 1) {
        if (!ImpAssign(g, 1)) return false;
      } else if (vImpVal[g] == 0) {
        if (l0 == 1 && !ImpAssign(g1, c1)) return false;
        if (l1 == 1 && !ImpAssign(g0, c0)) return false;
      }
    }
  }
  return true;
}

void Lsv_KlFlex_t::ImpUndo() {
  for (size_t i = 0; i < vImpTrail.size(); i++) vImpVal[vImpTrail[i]] = 2;
  vImpTrail.clear();
}

// Assumes that the leaves have the value u and propagates.  Returns false if
// this fails, i.e. if no PI assignment produces u.  On success the value of
// every node between the leaves and the roots is known.  ImpUndo() must be
// called afterwards in both cases.
bool Lsv_KlFlex_t::Imply(int u) {
  for (int i = 0; i < n; i++)
    if (!ImpAssign(pLeaves[i], (u >> (n - 1 - i)) & 1)) return false;
  return ImpPropagate(0);
}

static bool Lsv_KlRankGreater(const std::pair<int, int>& a, const std::pair<int, int>& b) {
  return a.first > b.first;
}

// Called after Imply(u).  Returns true if forcing the roots to c provably
// changes no CO for any PI assignment that produces u: the nodes above the
// roots are visited in topological order as long as their forced value is not
// known to be equal to their original value.  A forced value is known to be
// equal if both fanins are, or if it is the same constant as the original.
bool Lsv_KlFlex_t::DiesOut(int c) {
  ++dieStamp;
  vDieHeap.clear();
  for (int j = 0; j < m; j++) {
    int r = pRoots[j];
    assert(vImpVal[r] != 2);
    if (((c >> (m - 1 - j)) & 1) == vImpVal[r]) continue;
    if (vCoNum[r] > 0) return false;
    for (int e = vFoBeg[r]; e < vFoBeg[r + 1]; e++) {
      int g = vFoList[e];
      if (vRootIdx[g] >= 0 || vDieMark[g] == dieStamp) continue;
      vDieMark[g] = dieStamp;
      vDieHeap.push_back(std::make_pair(vRank[g], g));
      std::push_heap(vDieHeap.begin(), vDieHeap.end(), Lsv_KlRankGreater);
    }
  }
  while (!vDieHeap.empty()) {
    std::pop_heap(vDieHeap.begin(), vDieHeap.end(), Lsv_KlRankGreater);
    int t = vDieHeap.back().second;
    vDieHeap.pop_back();
    int val[2];
    bool fEq[2];
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[t] : vFan0[t];
      int j = vRootIdx[f];
      if (j >= 0) {
        val[e] = (c >> (m - 1 - j)) & 1;
        fEq[e] = val[e] == vImpVal[f];
      } else if (vDieMark[f] == dieStamp) {
        val[e] = vDieVal[f] & 3;
        fEq[e] = (vDieVal[f] >> 2) != 0;
      } else {
        val[e] = vImpVal[f];
        fEq[e] = true;
      }
      if (val[e] != 2) val[e] ^= (vCompl[t] >> e) & 1;
    }
    int v = vImpVal[t];
    bool fSame = true;
    if (!fEq[0] || !fEq[1]) {
      v = (val[0] == 0 || val[1] == 0) ? 0 : (val[0] == 1 && val[1] == 1) ? 1 : 2;
      fSame = v != 2 && v == vImpVal[t];
    }
    vDieVal[t] = (unsigned char)(v | (fSame ? 4 : 0));
    if (fSame) continue;
    if (vCoNum[t] > 0) return false;
    for (int e = vFoBeg[t]; e < vFoBeg[t + 1]; e++) {
      int g = vFoList[e];
      if (vRootIdx[g] >= 0 || vDieMark[g] == dieStamp) continue;
      vDieMark[g] = dieStamp;
      vDieHeap.push_back(std::make_pair(vRank[g], g));
      std::push_heap(vDieHeap.begin(), vDieHeap.end(), Lsv_KlRankGreater);
    }
  }
  return true;
}

// ---- SAT ----

// Collects the transitive fanin of the leaves (marked in vConeMark).
void Lsv_KlFlex_t::CollectCone() {
  if (fConeDone) return;
  fConeDone = true;
  vCone.clear();
  vStack.clear();
  for (int i = 0; i < n; i++) {
    vConeMark[pLeaves[i]] = stamp;
    vStack.push_back(pLeaves[i]);
  }
  while (!vStack.empty()) {
    int x = vStack.back();
    vStack.pop_back();
    vCone.push_back(x);
    if (vType[x] != LSV_OBJ_AND) continue;
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[x] : vFan0[x];
      if (vConeMark[f] == stamp) continue;
      vConeMark[f] = stamp;
      vStack.push_back(f);
    }
  }
}

// Decides with SAT whether some PI assignment produces the leaf value u; the
// CNF only holds the transitive fanin of the leaves.  Returns l_True (then
// vFixed gets the CI values of such an assignment), l_False, or l_Undef if
// fHard is not set and the question takes too many conflicts.
//
// The solver decides variable 0 first and then the variables with the largest
// index, so the CIs are numbered last: once they are decided, everything else
// follows by propagation.
int Lsv_KlFlex_t::LeavesProduced(int u, bool fHard) {
  if (!fConeCnf) {
    fConeCnf = true;
    CollectCone();
    nConeVars = 1;  // variable 0 is not used
    for (size_t i = 0; i < vCone.size(); i++)
      if (vType[vCone[i]] == LSV_OBJ_AND) vVarCone[vCone[i]] = nConeVars++;
    for (size_t i = 0; i < vCone.size(); i++)
      if (vType[vCone[i]] != LSV_OBJ_AND) vVarCone[vCone[i]] = nConeVars++;
    vConeCl.clear();
    lit cl[3];
    for (size_t i = 0; i < vCone.size(); i++) {
      int x = vCone[i];
      if (vType[x] != LSV_OBJ_AND) continue;
      int o = vVarCone[x], a = vVarCone[vFan0[x]], b = vVarCone[vFan1[x]];
      int ca = vCompl[x] & 1, cb = vCompl[x] >> 1;
      cl[0] = toLitCond(o, 1), cl[1] = toLitCond(a, ca);
      vConeCl.push_back(2), vConeCl.insert(vConeCl.end(), cl, cl + 2);
      cl[0] = toLitCond(o, 1), cl[1] = toLitCond(b, cb);
      vConeCl.push_back(2), vConeCl.insert(vConeCl.end(), cl, cl + 2);
      cl[0] = toLitCond(o, 0), cl[1] = toLitCond(a, !ca), cl[2] = toLitCond(b, !cb);
      vConeCl.push_back(3), vConeCl.insert(vConeCl.end(), cl, cl + 3);
    }
  }
  lit assump[LSV_KL_MAX_K];
  for (int i = 0; i < n; i++)
    assump[i] = toLitCond(vVarCone[pLeaves[i]], !((u >> (n - 1 - i)) & 1));
  int status;
  nSatCalls++;
  std::vector<unsigned char> vConeModel;
  if (fHard) {
    status = SolveHard(vConeCl, assump, n, nConeVars, vConeModel);
  } else {
    if (sh.fTest & 128) return l_Undef;  // testing: leave everything to the second pass
    if (!pSatCone) {
      pSatCone = sat_solver_new();
      sat_solver_setnvars(pSatCone, nConeVars);
      for (size_t i = 0; i < vConeCl.size(); i += vConeCl[i] + 1)
        sat_solver_addclause(pSatCone, &vConeCl[i + 1], &vConeCl[i + 1] + vConeCl[i]);
    }
    status = sat_solver_solve(pSatCone, assump, assump + n,
                              (sh.fTest & 64) ? 0 : LSV_KL_CONF_LIMIT, 0, 0, 0);
  }
  if (status != l_True) return status;
  for (size_t i = 0; i < vCone.size(); i++) {
    int x = vCone[i];
    if (vType[x] != LSV_OBJ_CI) continue;
    vFixed[x] = fHard ? vConeModel[vVarCone[x]]
                      : (unsigned char)sat_solver_var_value(pSatCone, vVarCone[x]);
  }
  return l_True;
}

void Lsv_KlFlex_t::MiterClause(lit* pBeg, lit* pEnd) {
  vMiterCl.push_back((int)(pEnd - pBeg));
  vMiterCl.insert(vMiterCl.end(), pBeg, pEnd);
}

// out = AND(in0 ^ c0, in1 ^ c1)
void Lsv_KlFlex_t::MiterAnd(int out, int in0, int c0, int in1, int c1) {
  lit cl[3];
  cl[0] = toLitCond(out, 1), cl[1] = toLitCond(in0, c0);
  MiterClause(cl, cl + 2);
  cl[0] = toLitCond(out, 1), cl[1] = toLitCond(in1, c1);
  MiterClause(cl, cl + 2);
  cl[0] = toLitCond(out, 0), cl[1] = toLitCond(in0, !c0), cl[2] = toLitCond(in1, !c1);
  MiterClause(cl, cl + 3);
}

// Builds the CNF for the questions "does some PI assignment produce u and
// change a CO when the roots are forced to c".  Every node t above the roots
// has its original variable, a copy variable (its value when the roots are
// forced) and a difference variable d_t <-> (original != copy).  The clauses
// d_t -> (d_f0 | d_f1) are implied, but they let unit propagation see that a
// difference which is blocked cannot show up further away.  If a CO differs,
// the differences form a path from a root to the driver of the CO; the path
// variables ask for such a path (a node on the path differs, and it drives a
// CO or has a fanout on the path), which guides the solver from the roots
// towards the COs.  The variable mu implies that some CO differs.  As in
// LeavesProduced, mu is variable 0 and the CIs are numbered last.
void Lsv_KlFlex_t::BuildMiter() {
  fMiterCnf = true;
  // the part of the original network that matters
  vRel.clear();
  vStack.clear();
  for (int pass = 0; pass < 3; pass++) {
    const int* pArr = pass == 0 ? vDrivers.data() : pass == 1 ? pRoots : pLeaves;
    int nArr = pass == 0 ? (int)vDrivers.size() : pass == 1 ? m : n;
    for (int i = 0; i < nArr; i++) {
      if (vRelMark[pArr[i]] == stamp) continue;
      vRelMark[pArr[i]] = stamp;
      vStack.push_back(pArr[i]);
    }
  }
  while (!vStack.empty()) {
    int x = vStack.back();
    vStack.pop_back();
    vRel.push_back(x);
    if (vType[x] != LSV_OBJ_AND) continue;
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[x] : vFan0[x];
      if (vRelMark[f] == stamp) continue;
      vRelMark[f] = stamp;
      vStack.push_back(f);
    }
  }
  // the nodes above the roots that reach a CO, in topological order
  vTfoRel.clear();
  for (size_t i = 0; i < vTfo.size(); i++)
    if (vRelMark[vTfo[i]] == stamp) vTfoRel.push_back(vTfo[i]);

  int nVars = 0;
  muVar = nVars++;
  for (size_t i = 0; i < vRel.size(); i++)
    if (vType[vRel[i]] == LSV_OBJ_AND) vVarOrig[vRel[i]] = nVars++;
  for (size_t i = 0; i < vTfoRel.size() + m; i++) {
    int t = i < vTfoRel.size() ? vTfoRel[i] : pRoots[i - vTfoRel.size()];
    if (i < vTfoRel.size()) vVarCopy[t] = nVars++;
    vVarDiff[t] = nVars++;
    vVarPath[t] = nVars++;
  }
  pVar0 = nVars;
  nVars += m;
  for (size_t i = 0; i < vRel.size(); i++)
    if (vType[vRel[i]] != LSV_OBJ_AND) vVarOrig[vRel[i]] = nVars++;
  nMiterVars = nVars;
  vMiterCl.clear();
  for (size_t i = 0; i < vRel.size(); i++) {
    int x = vRel[i];
    if (vType[x] != LSV_OBJ_AND) continue;
    MiterAnd(vVarOrig[x], vVarOrig[vFan0[x]], vCompl[x] & 1, vVarOrig[vFan1[x]], vCompl[x] >> 1);
  }
  std::vector<lit>& vLits = vTmp;
  lit cl[4];
  for (size_t i = 0; i < vTfoRel.size() + m; i++) {
    bool fRoot = i >= vTfoRel.size();
    int t = fRoot ? pRoots[i - vTfoRel.size()] : vTfoRel[i];
    int o = vVarOrig[t], d = vVarDiff[t];
    int c = fRoot ? pVar0 + vRootIdx[t] : vVarCopy[t];
    if (!fRoot) {
      int var[2], nCl = 0;
      cl[nCl++] = toLitCond(d, 1);
      for (int e = 0; e < 2; e++) {
        int f = e ? vFan1[t] : vFan0[t];
        if (vRootIdx[f] >= 0) {
          var[e] = pVar0 + vRootIdx[f];
          cl[nCl++] = toLitCond(vVarDiff[f], 0);
        } else if (vTfoMark[f] == stamp) {
          var[e] = vVarCopy[f];
          cl[nCl++] = toLitCond(vVarDiff[f], 0);
        } else {
          var[e] = vVarOrig[f];
        }
      }
      MiterAnd(c, var[0], vCompl[t] & 1, var[1], vCompl[t] >> 1);
      MiterClause(cl, cl + nCl);  // d_t -> (d_f0 | d_f1)
    }
    // d <-> (o != c)
    cl[0] = toLitCond(d, 1), cl[1] = toLitCond(o, 0), cl[2] = toLitCond(c, 0);
    MiterClause(cl, cl + 3);
    cl[0] = toLitCond(d, 1), cl[1] = toLitCond(o, 1), cl[2] = toLitCond(c, 1);
    MiterClause(cl, cl + 3);
    cl[0] = toLitCond(d, 0), cl[1] = toLitCond(o, 1), cl[2] = toLitCond(c, 0);
    MiterClause(cl, cl + 3);
    cl[0] = toLitCond(d, 0), cl[1] = toLitCond(o, 0), cl[2] = toLitCond(c, 1);
    MiterClause(cl, cl + 3);
    // path_t -> d_t, and path_t -> (path of some fanout) unless t drives a CO
    cl[0] = toLitCond(vVarPath[t], 1), cl[1] = toLitCond(d, 0);
    MiterClause(cl, cl + 2);
    if (vCoNum[t] > 0) continue;
    vLits.clear();
    vLits.push_back(toLitCond(vVarPath[t], 1));
    for (int e = vFoBeg[t]; e < vFoBeg[t + 1]; e++) {
      int g = vFoList[e];
      if (vRootIdx[g] < 0 && vRelMark[g] == stamp) vLits.push_back(toLitCond(vVarPath[g], 0));
    }
    MiterClause(vLits.data(), vLits.data() + vLits.size());
  }
  // mu -> (some CO differs), mu -> (a path starts at some root)
  vLits.clear();
  vLits.push_back(toLitCond(muVar, 1));
  for (size_t i = 0; i < vDrivers.size(); i++) vLits.push_back(toLitCond(vVarDiff[vDrivers[i]], 0));
  MiterClause(vLits.data(), vLits.data() + vLits.size());
  vLits.clear();
  vLits.push_back(toLitCond(muVar, 1));
  for (int j = 0; j < m; j++) vLits.push_back(toLitCond(vVarPath[pRoots[j]], 0));
  MiterClause(vLits.data(), vLits.data() + vLits.size());
}

// Given a satisfying assignment of the miter solver, returns the set of root
// values c for which forcing the roots to c changes a CO under the PI values
// of the assignment.  Bit c of a word holds the value of a node when the
// roots are forced to c.
uint64_t Lsv_KlFlex_t::SimulateModel() {
  for (size_t i = 0; i < vTfoRel.size(); i++) {
    int t = vTfoRel[i];
    uint64_t w[2];
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[t] : vFan0[t];
      if (vRootIdx[f] >= 0)
        w[e] = aPattern[vRootIdx[f]];
      else if (vTfoMark[f] == stamp)
        w[e] = vWord[f];
      else
        w[e] = MiterValue(vVarOrig[f]) ? full : 0;
      if ((vCompl[t] >> e) & 1) w[e] ^= full;
    }
    vWord[t] = w[0] & w[1];
  }
  uint64_t diff = 0;
  for (size_t i = 0; i < vDrivers.size(); i++) {
    int d = vDrivers[i];
    uint64_t forced = vRootIdx[d] >= 0 ? aPattern[vRootIdx[d]] : vWord[d];
    uint64_t orig = MiterValue(vVarOrig[d]) ? full : 0;
    diff |= forced ^ orig;
  }
  return diff;
}

// Solves a CNF with Kissat; the assumptions are added as unit clauses.  The
// clauses are stored as a length followed by the literals.  Returns l_True,
// l_False, or l_Undef if the deadline passes; in the first case vModelOut
// gets the value of every variable.
int Lsv_KlFlex_t::SolveHard(const std::vector<int>& vClauses, const lit* pAssump, int nAssump,
                            int nVars, std::vector<unsigned char>& vModelOut) {
#ifdef LSV_KL_USE_KISSAT
  kissat* pKissat = kissat_init();
  kissat_set_option(pKissat, "quiet", 1);
  for (size_t i = 0; i < vClauses.size(); i += vClauses[i] + 1) {
    for (int j = 1; j <= vClauses[i]; j++) {
      int l = vClauses[i + j];
      kissat_add(pKissat, (l & 1) ? -(1 + (l >> 1)) : 1 + (l >> 1));
    }
    kissat_add(pKissat, 0);
  }
  for (int i = 0; i < nAssump; i++) {
    kissat_add(pKissat, (pAssump[i] & 1) ? -(1 + (pAssump[i] >> 1)) : 1 + (pAssump[i] >> 1));
    kissat_add(pKissat, 0);
  }
  sh.lockKissat.Lock();
  sh.vKissat[id] = pKissat;
  sh.lockKissat.Unlock();
  int res = Lsv_KlNow() > sh.deadline ? 0 : kissat_solve(pKissat);
  sh.lockKissat.Lock();
  sh.vKissat[id] = NULL;
  sh.lockKissat.Unlock();
  if (res == 10) {
    vModelOut.resize(nVars);
    for (int v = 0; v < nVars; v++) vModelOut[v] = kissat_value(pKissat, v + 1) > 0;
  }
  kissat_release(pKissat);
  return res == 10 ? l_True : res == 20 ? l_False : l_Undef;
#else
  sat_solver* pSat = sat_solver_new();
  sat_solver_setnvars(pSat, nVars);
  for (size_t i = 0; i < vClauses.size(); i += vClauses[i] + 1)
    sat_solver_addclause(pSat, (lit*)&vClauses[i + 1], (lit*)&vClauses[i + 1] + vClauses[i]);
  int status = l_Undef;  // the solver keeps what it learned between the calls
  while (status == l_Undef && Lsv_KlNow() <= sh.deadline)
    status = sat_solver_solve(pSat, (lit*)pAssump, (lit*)pAssump + nAssump, 100000, 0, 0, 0);
  if (status == l_True) {
    vModelOut.resize(nVars);
    for (int v = 0; v < nVars; v++) vModelOut[v] = (unsigned char)sat_solver_var_value(pSat, v);
  }
  sat_solver_delete(pSat);
  return status;
#endif
}

// Settles the open root values of the leaf value u with SAT.  In the first
// pass (fHard not set) the solver gives up after LSV_KL_CONF_LIMIT conflicts;
// returns false if a question is left for the second pass.  After the
// deadline, the open root values are left allowed.
bool Lsv_KlFlex_t::SolveLeafValue(int u, bool fHard) {
  bool fComplete = true;
  for (int c = 0; c < (1 << m) && !vDone[u]; c++) {
    if (vOrigC[u] >= 0 && !((Pending(u) >> c) & 1)) continue;
    if (vOrigC[u] < 0 && (((vBad[u] | vGood[u]) >> c) & 1)) continue;
    if (Lsv_KlNow() > sh.deadline) {
      sh.nGivenUp++;
      continue;
    }
    if (!fHard && ((sh.fTest & 128) || nUndecided >= 2)) return false;
    if (!fMiterCnf) BuildMiter();
    lit assump[LSV_KL_MAX_K + LSV_KL_MAX_L + 1];
    for (int i = 0; i < n; i++)
      assump[i] = toLitCond(vVarOrig[pLeaves[i]], !((u >> (n - 1 - i)) & 1));
    for (int j = 0; j < m; j++) assump[n + j] = toLitCond(pVar0 + j, !((c >> (m - 1 - j)) & 1));
    assump[n + m] = toLitCond(muVar, 0);
    double start = Lsv_KlNow();
    int status;
    vModel.clear();
    nSatCalls++, nStatMiter++;
    if (fHard) {
      status = SolveHard(vMiterCl, assump, n + m + 1, nMiterVars, vModel);
    } else {
      if (!pSatMiter) {
        pSatMiter = sat_solver_new();
        sat_solver_setnvars(pSatMiter, nMiterVars);
        for (size_t i = 0; i < vMiterCl.size(); i += vMiterCl[i] + 1)
          sat_solver_addclause(pSatMiter, &vMiterCl[i + 1], &vMiterCl[i + 1] + vMiterCl[i]);
      }
      status = sat_solver_solve(pSatMiter, assump, assump + n + m + 1,
                                (sh.fTest & 64) ? 0 : LSV_KL_CONF_LIMIT, 0, 0, 0);
    }
    if (sh.fVerbose > 2)
      fprintf(stderr, "   root %d u=%d c=%d%s: %s, %.3f s\n", pRoots[0], u, c, fHard ? " (hard)" : "",
              status == l_True ? "SAT" : status == l_False ? "UNSAT" : "postponed",
              Lsv_KlNow() - start);
    if (status == l_Undef) {
      if (fHard) {  // the deadline passed
        sh.nGivenUp++;
      } else {
        fComplete = false;
        nUndecided++;
      }
      continue;
    }
    if (status == l_False) {
      vGood[u] |= (uint64_t)1 << c;
      continue;
    }
    // a PI assignment that produces u and changes a CO for c, maybe for other
    // root values as well
    if (!vSeen[u]) {
      int cOrig = 0;
      for (int j = 0; j < m; j++) cOrig = (cOrig << 1) | MiterValue(vVarOrig[pRoots[j]]);
      assert(vOrigC[u] < 0 || vOrigC[u] == cOrig);
      vSeen[u] = 1;
      vOrigC[u] = cOrig;
    }
    uint64_t bad = SimulateModel() | ((uint64_t)1 << c);
    assert(!(bad & vGood[u]) && !((bad >> vOrigC[u]) & 1));
    vBad[u] |= bad;
    if (!(sh.fTest & (1 | 32))) SampleModel();
    Close();
  }
  return fComplete;
}

// ---- regions and tasks ----

// Makes region r the current region.  With fFanout, the transitive fanout of
// the roots is collected as well; returns false if no CO depends on the roots.
bool Lsv_KlFlex_t::SetRegion(long long r, bool fFanout) {
  const int* p = &(*sh.pRegs)[sh.vRegPos[r]];
  vR.assign(p + 2, p + 2 + p[0]);
  vU.assign(p + 2 + p[0], p + 2 + p[0] + p[1]);
  std::sort(vR.begin(), vR.end());
  std::sort(vU.begin(), vU.end());
  pRoots = vR.data(), m = (int)vR.size(), pLeaves = vU.data(), n = (int)vU.size(), nU = 1 << n;
  full = m == 6 ? ~(uint64_t)0 : (((uint64_t)1 << (1 << m)) - 1);
  if (!fFanout) return true;
  ++stamp;
  fConeDone = fConeCnf = fMiterCnf = false;
  nUndecided = 0;
  for (int j = 0; j < m; j++) {
    vRootIdx[pRoots[j]] = j;
    aPattern[j] = 0;
    for (int c = 0; c < (1 << m); c++)
      if ((c >> (m - 1 - j)) & 1) aPattern[j] |= (uint64_t)1 << c;
  }
  CollectTfo();
  vBad.assign(nU, 0);
  vGood.assign(nU, 0);
  vSeen.assign(nU, 0);
  vOrigC.assign(nU, -1);
  vDone.assign(nU, 0);
  nOpen = nU;
  return !vDrivers.empty();
}

void Lsv_KlFlex_t::EndRegion() {
  if (pSatCone) sat_solver_delete(pSatCone), pSatCone = NULL;
  if (pSatMiter) sat_solver_delete(pSatMiter), pSatMiter = NULL;
  for (int j = 0; j < m; j++) vRootIdx[pRoots[j]] = -1;
}

// First pass: computes A(u) for every leaf value u of region r, except for
// the leaf values with hard SAT questions, which become tasks.
void Lsv_KlFlex_t::RunRegion(long long r) {
  const int fTest = sh.fTest;
  uint64_t* pMasks = &sh.vMasks[sh.vMaskPos[r]];
  if (!SetRegion(r, true)) {  // no CO depends on the roots: everything is allowed
    for (int u = 0; u < nU; u++) pMasks[u] = full;
    EndRegion();
    return;
  }

  // After the deadline, only a few patterns are simulated (see SolveLeafValue).
  bool fLate = Lsv_KlNow() > sh.deadline;

  // 1. the shared random patterns (a few first) and the pool
  if (!(fTest & 1)) {
    Simulate(sh.vSim.data(), LSV_KL_SIM_WORDS, 0, LSV_KL_SIM_FIRST, false);
    Close();
    for (int u = 0; u < nU && !(fTest & 2) && !fLate; u++) {
      if (vDone[u] || vSeen[u]) continue;
      bool fProduced = Imply(u);  // not seen so far: maybe it is never produced
      ImpUndo();
      if (!fProduced) vDone[u] = 1, nOpen--, nStatImp++;
    }
    if (nOpen > 0 && !fLate) {
      Simulate(sh.vSim.data(), LSV_KL_SIM_WORDS, LSV_KL_SIM_FIRST,
               LSV_KL_SIM_WORDS - LSV_KL_SIM_FIRST, false);
      if (nPoolPat > 0) Simulate(vPool.data(), LSV_KL_POOL_WORDS, 0, PoolWords(), false);
      Close();
    }
  }

  // 2. unit propagation: leaf values that are never produced, original root
  //    values, and root values that are blocked
  for (int u = 0; u < nU && nOpen > 0 && !(fTest & 2) && !fLate; u++) {
    if (vDone[u]) continue;
    if (!Imply(u)) {
      ImpUndo();
      assert(!vSeen[u]);
      vDone[u] = 1, nOpen--, nStatImp++;
      continue;
    }
    int c = 0;
    for (int j = 0; j < m; j++) c = (c << 1) | vImpVal[pRoots[j]];
    assert(vOrigC[u] < 0 || vOrigC[u] == c);
    vOrigC[u] = c;
    uint64_t pending = Pending(u);
    for (c = 0; c < (1 << m); c++)
      if (((pending >> c) & 1) && DiesOut(c)) vGood[u] |= (uint64_t)1 << c, nStatDie++;
    ImpUndo();
  }
  Close();

  // 3. patterns around an assignment that produces the leaf value
  fLate = fLate || Lsv_KlNow() > sh.deadline;
  for (int u = 0; u < nU && nOpen > 0 && !(fTest & 4) && !fLate; u++) {
    if (vDone[u]) continue;
    if (vSeen[u]) {
      if (!FindPattern(u)) continue;
    } else {
      int status = LeavesProduced(u, false);
      if (status == l_Undef) continue;
      if (status == l_False) {  // never produced: everything is allowed
        vDone[u] = 1, nOpen--, nStatCone++;
        continue;
      }
    }
    SampleCone();
    assert(vSeen[u]);
    Close();
  }

  // 4. SAT; what takes too long becomes a task for the second pass
  for (int u = 0; u < nU && nOpen > 0; u++) {
    if (vDone[u]) continue;
    if (SolveLeafValue(u, false)) {
      if (!vDone[u]) vDone[u] = 1, nOpen--;
      continue;
    }
    Lsv_KlTask_t task;
    task.reg = r, task.u = u, task.origC = vOrigC[u], task.seen = vSeen[u];
    task.bad = vBad[u], task.good = vGood[u];
    sh.lock.Lock();
    sh.vTasks.push_back(task);
    sh.lock.Unlock();
    nStatHard++;
  }
  for (int u = 0; u < nU; u++) pMasks[u] = full & ~vBad[u];
  EndRegion();
}

// Second pass: settles one leaf value whose questions were postponed.
void Lsv_KlFlex_t::RunTask(const Lsv_KlTask_t& task) {
  const int u = task.u;
  SetRegion(task.reg, true);
  for (int v = 0; v < nU; v++) vDone[v] = 1;
  vDone[u] = 0, nOpen = 1;
  vBad[u] = task.bad, vGood[u] = task.good, vOrigC[u] = task.origC, vSeen[u] = (unsigned char)task.seen;
  // patterns that settled questions of other tasks
  if (nPoolPat > 0 && vSeen[u] && !(sh.fTest & 1)) {
    Simulate(vPool.data(), LSV_KL_POOL_WORDS, 0, PoolWords(), false);
    Close();
  }
  if (!vDone[u] && !vSeen[u] && !(sh.fTest & 4)) {
    int status = LeavesProduced(u, true);
    if (status == l_False) {
      vDone[u] = 1, nOpen--, nStatCone++;  // never produced: everything is allowed
    } else if (status == l_Undef) {
      vDone[u] = 1, nOpen--, sh.nGivenUp++;  // the deadline passed
    } else if (!(sh.fTest & 1)) {
      SampleCone();
      Close();
    }
  }
  if (!vDone[u]) SolveLeafValue(u, true);
  sh.vMasks[sh.vMaskPos[task.reg] + u] = full & ~vBad[u];
  EndRegion();
}

// ---- output ----

static inline void Lsv_KlAppendInt(std::string& s, int v) {
  char buf[16];
  int n = 0;
  do buf[n++] = (char)('0' + v % 10); while ((v /= 10) > 0);
  while (n > 0) s.push_back(buf[--n]);
}

static inline void Lsv_KlAppendHex(std::string& s, uint64_t v) {
  char buf[20];
  int n = 0;
  do buf[n++] = "0123456789ABCDEF"[v & 15]; while ((v >>= 4) > 0);
  while (n > 0) s.push_back(buf[--n]);
}

// Appends the line of the KL cut (pLeaves, vRoots), where vRoots contains the
// exits pRoots of the region and possibly more nodes of the region.  pMasks is
// the flexibility of (pLeaves, pRoots); the value of a root that is not an exit
// is never observed.
void Lsv_KlFlex_t::PrintLine(const std::vector<int>& vRoots, const uint64_t* pMasks) {
  int m2 = (int)vRoots.size();
  for (int i = 0; i < m2; i++) {
    if (i) sOut.push_back(' ');
    Lsv_KlAppendInt(sOut, vRoots[i]);
  }
  sOut.push_back(':');
  for (int i = 0; i < n; i++) {
    sOut.push_back(' ');
    Lsv_KlAppendInt(sOut, pLeaves[i]);
  }
  sOut.push_back(':');
  if (m2 == m) {
    for (int u = 0; u < nU; u++) {
      sOut.push_back(' ');
      Lsv_KlAppendHex(sOut, pMasks[u]);
    }
  } else {
    // exitOf[c2]: the values of the exits when the roots have the values c2
    int shift[LSV_KL_MAX_L], exitOf[1 << LSV_KL_MAX_L];
    for (int j = 0, i = 0; j < m; j++) {
      while (vRoots[i] != pRoots[j]) i++;
      shift[j] = m2 - 1 - i;
    }
    for (int c2 = 0; c2 < (1 << m2); c2++) {
      int c = 0;
      for (int j = 0; j < m; j++) c = (c << 1) | ((c2 >> shift[j]) & 1);
      exitOf[c2] = c;
    }
    for (int u = 0; u < nU; u++) {
      uint64_t mask = 0;
      for (int c2 = 0; c2 < (1 << m2); c2++) mask |= ((pMasks[u] >> exitOf[c2]) & 1) << c2;
      sOut.push_back(' ');
      Lsv_KlAppendHex(sOut, mask);
    }
  }
  sOut.push_back('\n');
  nLines++;
}

// Appends the lines of all KL cuts of the current region: the roots are the
// exits plus up to L - m other nodes of the region.
void Lsv_KlFlex_t::PrintRegion(const uint64_t* pMasks) {
  // the nodes of the region that are not exits
  std::vector<int> vOthers;
  ++dieStamp;
  vStack.clear();
  for (int i = 0; i < n; i++) vDieMark[pLeaves[i]] = dieStamp;
  for (int j = 0; j < m; j++) {
    vDieMark[pRoots[j]] = dieStamp;
    vStack.push_back(pRoots[j]);
  }
  while (!vStack.empty()) {
    int x = vStack.back();
    vStack.pop_back();
    for (int e = 0; e < 2; e++) {
      int f = e ? vFan1[x] : vFan0[x];
      if (vDieMark[f] == dieStamp) continue;
      vDieMark[f] = dieStamp;
      vOthers.push_back(f);
      vStack.push_back(f);
    }
  }
  std::sort(vOthers.begin(), vOthers.end());

  std::vector<int> vRoots(pRoots, pRoots + m);
  PrintLine(vRoots, pMasks);
  // all subsets of vOthers with at most L - m nodes
  int nExtra = std::min(sh.L - m, (int)vOthers.size());
  std::vector<int> vIdx;
  for (int e = 1; e <= nExtra; e++) {
    vIdx.resize(e);
    for (int i = 0; i < e; i++) vIdx[i] = i;
    while (true) {
      vRoots.assign(pRoots, pRoots + m);
      for (int i = 0; i < e; i++) vRoots.push_back(vOthers[vIdx[i]]);
      std::sort(vRoots.begin(), vRoots.end());
      PrintLine(vRoots, pMasks);
      int i = e - 1;
      while (i >= 0 && vIdx[i] == (int)vOthers.size() - e + i) i--;
      if (i < 0) break;
      vIdx[i]++;
      for (int j = i + 1; j < e; j++) vIdx[j] = vIdx[j - 1] + 1;
    }
  }
}

void Lsv_KlFlex_t::Run() {
  while (true) {
    long long i = sh.next.fetch_add(1);
    if (sh.phase == 0) {  // first pass over the regions
      if (i >= sh.nRegs) break;
      double start = Lsv_KlNow();
      long long nCalls = nSatCalls, nHard = nStatHard;
      RunRegion(i);
      if (sh.fVerbose > 1)
        fprintf(stderr, "region %lld/%lld: m=%d n=%d root=%d tfo=%d sat calls=%lld postponed=%lld time=%.2f s\n",
                i + 1, sh.nRegs, m, n, pRoots[0], (int)vTfo.size(), nSatCalls - nCalls,
                nStatHard - nHard, Lsv_KlNow() - start);
    } else if (sh.phase == 1) {  // second pass: the hard questions
      if (i >= (long long)sh.vTasks.size()) break;
      double start = Lsv_KlNow();
      RunTask(sh.vTasks[i]);
      if (sh.fVerbose > 1)
        fprintf(stderr, "task %lld/%lld: region %lld u=%d time=%.2f s\n", i + 1,
                (long long)sh.vTasks.size(), sh.vTasks[i].reg + 1, sh.vTasks[i].u,
                Lsv_KlNow() - start);
    } else {  // output
      if (i >= sh.nRegs) break;
      SetRegion(i, false);
      sOut.clear();
      PrintRegion(&sh.vMasks[sh.vMaskPos[i]]);
      sh.vOut[i].swap(sOut);
    }
  }
}

#ifdef LSV_KL_USE_THREADS
void* Lsv_KlFlexThread(void* pArg) {
  ((Lsv_KlFlex_t*)pArg)->Run();
  return NULL;
}
#endif

// Lets up to nItems workers run in parallel (one per thread, the calling
// thread is one of them) until the current phase is done.
void Lsv_KlRunPhase(Lsv_KlShared_t& sh, std::vector<Lsv_KlFlex_t*>& vWorkers, int phase,
                    long long nItems) {
  sh.phase = phase;
  sh.next = 0;
  int nWorkers = Lsv_KlThreadNum(sh.fTest, nItems);
  while ((int)vWorkers.size() < nWorkers)
    vWorkers.push_back(new Lsv_KlFlex_t(sh, (int)vWorkers.size()));
#ifdef LSV_KL_USE_THREADS
  std::vector<pthread_t> vThreads(nWorkers);
  std::vector<char> vStarted(nWorkers, 0);
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, (size_t)16 << 20);
  for (int i = 1; i < nWorkers; i++)
    vStarted[i] = pthread_create(&vThreads[i], &attr, Lsv_KlFlexThread, vWorkers[i]) == 0;
  pthread_attr_destroy(&attr);
#endif
  vWorkers[0]->Run();
#ifdef LSV_KL_USE_THREADS
  for (int i = 1; i < nWorkers; i++)
    if (vStarted[i]) pthread_join(vThreads[i], NULL);
#endif
}

// Returns false if the network is not a structurally hashed AIG.
bool Lsv_KlFlexRun(Abc_Ntk_t* pNtk, int k, int l, bool fLiteral, double timeLimit, int fVerbose,
                   int fTest) {
  double clk = Lsv_KlNow();
  Lsv_KlNtk_t ntk;
  if (!ntk.Init(pNtk)) return false;

  // the regions of maximum size
  std::vector<int> vRegs;
  long long nRegs;
  Lsv_KlFindRegions(ntk, k, l, fLiteral, fVerbose, fTest, vRegs, &nRegs);
  if (nRegs == 0) return true;
  double clkFlex = Lsv_KlNow();

  Lsv_KlShared_t sh;
  sh.pNtk = &ntk;
  sh.L = l;
  sh.fVerbose = fVerbose;
  sh.fTest = fTest;
  sh.deadline = clk + timeLimit;
  sh.nGivenUp = 0;
#ifdef LSV_KL_USE_KISSAT
  sh.vKissat.assign(LSV_KL_MAX_THREADS + 1, (kissat*)NULL);
  sh.fStopWatchdog = false;
#endif
  sh.pRegs = &vRegs;
  sh.nRegs = nRegs;
  sh.vRegPos.resize(nRegs);
  sh.vMaskPos.resize(nRegs);
  size_t pos = 0, nMasks = 0;
  for (long long r = 0; r < nRegs; r++) {
    sh.vRegPos[r] = pos;
    sh.vMaskPos[r] = nMasks;
    nMasks += (size_t)1 << vRegs[pos + 1];
    pos += 2 + vRegs[pos] + vRegs[pos + 1];
  }
  sh.vMasks.assign(nMasks, 0);
  sh.vOut.resize(nRegs);
  std::vector<Lsv_KlFlex_t*> vWorkers;
  double clkTasks = clkFlex;
  if (!(fTest & 8)) {  // (8: testing, print the cuts without their flexibility)
    if (!(fTest & 1)) {
      // Random patterns for all regions.  The first words are uniform; in the
      // others the CIs are biased towards 0 or 1 (in arithmetic circuits, some
      // values only occur when the operands are almost all 0 or all 1).
      // Bias b > 0 gives a 1 with probability 2^-(b+1), bias -b a 0.
      static const int pModeBias[8][3] = {{0, 0, 0},  {0, 0, 0},  {1, 1, 1},  {-1, -1, -1},
                                          {3, 3, 3},  {-3, -3, -3}, {3, 0, -3}, {1, -1, 1}};
      uint64_t seed = 0x2545F4914F6CDD1DULL;
      sh.vSim.assign((size_t)ntk.nObjs * LSV_KL_SIM_WORDS, 0);
      for (int w = 0; w < LSV_KL_SIM_WORDS; w++) {
        const int* pBias = pModeBias[w < LSV_KL_SIM_FIRST ? 0 : (w - LSV_KL_SIM_FIRST) % 8];
        for (size_t i = 0; i < ntk.vCis.size(); i++) {
          int b = pBias[Lsv_KlRandom(&seed) % 3];  // modes 6 and 7 mix the biases per CI
          uint64_t x = Lsv_KlRandom(&seed);
          for (int j = 0; j < (b < 0 ? -b : b); j++)
            x = b > 0 ? (x & Lsv_KlRandom(&seed)) : (x | Lsv_KlRandom(&seed));
          sh.vSim[(size_t)ntk.vCis[i] * LSV_KL_SIM_WORDS + w] = x;
        }
      }
      Lsv_KlSimulateNtk(ntk, sh.vSim.data(), LSV_KL_SIM_WORDS, 0, LSV_KL_SIM_WORDS);
    }
    Lsv_KlRunPhase(sh, vWorkers, 0, nRegs);
    clkTasks = Lsv_KlNow();
    if (fVerbose && !sh.vTasks.empty())
      fprintf(stderr, "first pass %.2f s, %lld leaf values postponed\n", clkTasks - clkFlex,
              (long long)sh.vTasks.size());
#if defined(LSV_KL_USE_THREADS) && defined(LSV_KL_USE_KISSAT)
    pthread_t watchdog;
    bool fWatchdog = !sh.vTasks.empty() && pthread_create(&watchdog, NULL, Lsv_KlWatchdog, &sh) == 0;
#endif
    Lsv_KlRunPhase(sh, vWorkers, 1, (long long)sh.vTasks.size());
#if defined(LSV_KL_USE_THREADS) && defined(LSV_KL_USE_KISSAT)
    sh.fStopWatchdog = true;
    if (fWatchdog) pthread_join(watchdog, NULL);
#endif
  }
  double clkOut = Lsv_KlNow();
  Lsv_KlRunPhase(sh, vWorkers, 2, nRegs);
  for (long long r = 0; r < nRegs; r++) fwrite(sh.vOut[r].data(), 1, sh.vOut[r].size(), stdout);
  fflush(stdout);

  long long nLines = 0, nSatCalls = 0, nImp = 0, nDie = 0, nCone = 0, nMiter = 0, nPool = 0;
  for (size_t i = 0; i < vWorkers.size(); i++) {
    Lsv_KlFlex_t* p = vWorkers[i];
    nLines += p->nLines, nSatCalls += p->nSatCalls, nImp += p->nStatImp, nDie += p->nStatDie;
    nCone += p->nStatCone, nMiter += p->nStatMiter, nPool += p->nStatPool;
    delete p;
  }
  if (sh.nGivenUp > 0)
    fprintf(stderr, "lsv_kl_flex: warning: the time limit of %.0f s was reached; %lld SAT questions "
                    "were given up, so some flexibilities may be too large\n",
            timeLimit, (long long)sh.nGivenUp);
  if (fVerbose) {
    fprintf(stderr, "lines = %lld  threads = %d  sat calls = %lld (miter %lld)  postponed leaf values = %lld\n",
            nLines, (int)vWorkers.size(), nSatCalls, nMiter, (long long)sh.vTasks.size());
    fprintf(stderr, "never produced: %lld by propagation, %lld by sat  blocked: %lld  pooled patterns: %lld\n",
            nImp, nCone, nDie, nPool);
    fprintf(stderr, "time: first pass %.2f s, second pass %.2f s, output %.2f s, total %.2f s\n",
            clkTasks - clkFlex, clkOut - clkTasks, Lsv_KlNow() - clkOut, Lsv_KlNow() - clk);
  }
  return true;
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int fVerbose = 0, fTest = 0;
  bool fLiteral = LSV_KL_LITERAL_INTERIOR;
  double timeLimit = LSV_KL_TIME_LIMIT;
  long k, l;
  char* pEnd;
  int c;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "Ttivh")) != EOF) {
    switch (c) {
      case 'T':
        if (globalUtilOptind >= argc) goto usage;
        timeLimit = atof(argv[globalUtilOptind++]);
        if (timeLimit <= 0) goto usage;
        break;
      case 'i':
        fLiteral = !fLiteral;
        break;
      case 't':
        if (globalUtilOptind >= argc) goto usage;
        fTest = atoi(argv[globalUtilOptind++]);
        break;
      case 'v':
        fVerbose++;
        break;
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) goto usage;
  k = strtol(argv[globalUtilOptind], &pEnd, 10);
  if (*pEnd != '\0' || k < 1 || k > LSV_KL_MAX_K) {
    Abc_Print(-1, "k must be an integer from 1 to %d.\n", LSV_KL_MAX_K);
    return 1;
  }
  l = strtol(argv[globalUtilOptind + 1], &pEnd, 10);
  if (*pEnd != '\0' || l < 1 || l > LSV_KL_MAX_L) {
    Abc_Print(-1, "l must be an integer from 1 to %d.\n", LSV_KL_MAX_L);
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
  if (!Lsv_KlFlexRun(pNtk, (int)k, (int)l, fLiteral, timeLimit, fVerbose, fTest)) {
    Abc_Print(-1, "The AIG is not structurally hashed; run \"strash\" first.\n");
    return 1;
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-T <sec>] [-t <num>] [-ivh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts with at most k leaves and l roots,\n");
  Abc_Print(-2, "\t        and their flexibility\n");
  Abc_Print(-2, "\t<k>   : max number of leaves, from 1 to %d\n", LSV_KL_MAX_K);
  Abc_Print(-2, "\t<l>   : max number of roots, from 1 to %d\n", LSV_KL_MAX_L);
  Abc_Print(-2, "\t-T sec: time after which open SAT questions are given up [default = %.0f]\n",
            LSV_KL_TIME_LIMIT);
  Abc_Print(-2, "\t-t num: for testing, the sum of the parts of the flexibility computation\n");
  Abc_Print(-2, "\t        to switch off: 1 simulation, 2 unit propagation, 4 small SAT solver,\n");
  Abc_Print(-2, "\t        8 everything (cuts only), 16 threads, 32 pattern pool, 64 second pass,\n");
  Abc_Print(-2, "\t        128 first SAT pass; 256 runs the search on threads even if it is small\n");
  Abc_Print(-2, "\t        [default = 0]\n");
  Abc_Print(-2, "\t-i    : toggle the reading of the interior: the nodes visited from the roots\n");
  Abc_Print(-2, "\t        before the leaves (guidelines), or all nodes on a path from a root\n");
  Abc_Print(-2, "\t        to a leaf (literal) [default = %s]\n", LSV_KL_LITERAL_INTERIOR ? "literal" : "guidelines");
  Abc_Print(-2, "\t-v    : print statistics to stderr (repeat for more) [default = no]\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
