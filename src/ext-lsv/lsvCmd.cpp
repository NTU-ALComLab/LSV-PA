#include <stdint.h>
#include <algorithm>
#include <set>
#include <unordered_map>
#include <vector>

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/glucose2/AbcGlucose2.h"

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTt, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBddSize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void destroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer); }
} lsvPackageRegistrationManager;

void Lsv_NtkPrintNodes(Abc_Ntk_t* pNtk) {
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    printf("Object Id = %d, name = %s\n", Abc_ObjId(pObj), Abc_ObjName(pObj));
    Abc_Obj_t* pFanin;
    int j;
    Abc_ObjForEachFanin(pObj, pFanin, j) {
      printf("  Fanin-%d: Id = %d, name = %s\n", j, Abc_ObjId(pFanin),
             Abc_ObjName(pFanin));
    }
    if (Abc_NtkHasSop(pNtk)) {
      printf("The SOP of this node:\n%s", (char*)pObj->pData);
    }
  }
}

int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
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
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  Lsv_NtkPrintNodes(pNtk);
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_print_nodes [-h]\n");
  Abc_Print(-2, "\t        prints the nodes in the network\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

// ---------------------------------------------------------------------------
// k-feasible cuts with truth tables and BDD sizes
//
// The cuts are enumerated bottom-up. The cuts of an AND node are the node
// itself and the unions of one cut of each fanin; a cut is dropped when
// another cut of the same node is a subset of it. Since k <= 6, the function
// of a cut fits in one 64-bit word and is kept with the cut, so the truth
// table of a merged cut is the AND of the two fanin tables after both are
// rewritten over the merged leaves. The BDD is built from the truth table.
//
// Example with leaves {2, 5}: bit 0 of the table is the value for (2,5) =
// (0,0), bit 1 for (0,1), bit 2 for (1,0) and bit 3 for (1,1).
// ---------------------------------------------------------------------------

#define LSV_CUT_MAX 6

// A cut of an AIG node. The truth table is indexed by the leaf values with
// pLeaves[0] as the most significant bit of the index.
struct Lsv_Cut_t {
  int nLeaves;
  int pLeaves[LSV_CUT_MAX];  // sorted in ascending order
  uint64_t uSign;            // bit (Id % 64) is set for every leaf
  uint64_t uTruth;
};

typedef std::vector<Lsv_Cut_t> Lsv_CutVec_t;

static inline uint64_t Lsv_TruthMask(int nVars) {
  return nVars == 6 ? ~(uint64_t)0 : ((uint64_t)1 << (1 << nVars)) - 1;
}

static Lsv_Cut_t Lsv_CutUnit(int Id) {
  Lsv_Cut_t Cut;
  Cut.nLeaves = 1;
  Cut.pLeaves[0] = Id;
  Cut.uSign = (uint64_t)1 << (Id & 63);
  Cut.uTruth = 2;
  return Cut;
}

static inline int Lsv_SignExceeds(uint64_t uSign, int k) {
  int nOnes = 0;
  for (; uSign; uSign &= uSign - 1)
    if (++nOnes > k) return 1;
  return 0;
}

// Returns 1 if all leaves of Small are also leaves of Big.
static int Lsv_CutContains(const Lsv_Cut_t& Big, const Lsv_Cut_t& Small) {
  if (Small.nLeaves > Big.nLeaves || (Small.uSign & ~Big.uSign)) return 0;
  int i = 0;
  for (int j = 0; j < Big.nLeaves && i < Small.nLeaves; ++j) {
    if (Small.pLeaves[i] == Big.pLeaves[j])
      ++i;
    else if (Small.pLeaves[i] < Big.pLeaves[j])
      return 0;
  }
  return i == Small.nLeaves;
}

// Computes the union of the leaves of two cuts. Bit p of *pMask0 (*pMask1) is
// set if the leaf at position p of the result is a leaf of C0 (C1).
// Returns 0 if the union has more than k leaves.
static int Lsv_CutMerge(const Lsv_Cut_t& C0, const Lsv_Cut_t& C1, int k,
                        Lsv_Cut_t& Cut, unsigned* pMask0, unsigned* pMask1) {
  int i = 0, j = 0, n = 0;
  *pMask0 = *pMask1 = 0;
  while (i < C0.nLeaves || j < C1.nLeaves) {
    if (n == k) return 0;
    if (j == C1.nLeaves ||
        (i < C0.nLeaves && C0.pLeaves[i] < C1.pLeaves[j])) {
      *pMask0 |= 1u << n;
      Cut.pLeaves[n++] = C0.pLeaves[i++];
    } else if (i == C0.nLeaves || C1.pLeaves[j] < C0.pLeaves[i]) {
      *pMask1 |= 1u << n;
      Cut.pLeaves[n++] = C1.pLeaves[j++];
    } else {
      *pMask0 |= 1u << n;
      *pMask1 |= 1u << n;
      Cut.pLeaves[n++] = C0.pLeaves[i++];
      ++j;
    }
  }
  Cut.nLeaves = n;
  Cut.uSign = C0.uSign | C1.uSign;
  return 1;
}

// Adds a variable the function does not depend on to a truth table of nVars
// variables. iVar is counted from the least significant variable of the
// index, so every block of 2^iVar bits appears twice in the result.
static uint64_t Lsv_TruthAddVar(uint64_t uTruth, int nVars, int iVar) {
  int nWidth = 1 << iVar;
  uint64_t uBlock = ((uint64_t)1 << nWidth) - 1;
  uint64_t uRes = 0;
  for (int b = (1 << (nVars - iVar)) - 1; b >= 0; --b) {
    uint64_t x = (uTruth >> (b * nWidth)) & uBlock;
    uRes |= (x | (x << nWidth)) << (2 * b * nWidth);
  }
  return uRes;
}

// Rewrites the truth table of a cut with nOld leaves as a truth table over
// the nNew leaves of a larger cut. uMask marks the positions of the old
// leaves in the larger cut. The missing leaves are added from the last
// position to the first, so the leaves behind a new one are already there.
static uint64_t Lsv_TruthExpand(uint64_t uTruth, int nOld, unsigned uMask,
                                int nNew) {
  int nVars = nOld;
  for (int p = nNew - 1; p >= 0 && nVars < nNew; --p)
    if (!((uMask >> p) & 1))
      uTruth = Lsv_TruthAddVar(uTruth, nVars++, nNew - 1 - p);
  return uTruth;
}

// Derives the cuts of an AND node from the cuts of its two fanins.
static void Lsv_NodeCuts(Abc_Obj_t* pObj, int k, const Lsv_CutVec_t& vCuts0,
                         const Lsv_CutVec_t& vCuts1, Lsv_CutVec_t& vCuts) {
  int fCompl0 = Abc_ObjFaninC0(pObj);
  int fCompl1 = Abc_ObjFaninC1(pObj);
  unsigned uMask0, uMask1;
  Lsv_Cut_t Cut;
  vCuts.clear();
  vCuts.push_back(Lsv_CutUnit(Abc_ObjId(pObj)));
  for (size_t a = 0; a < vCuts0.size(); ++a) {
    const Lsv_Cut_t& C0 = vCuts0[a];
    for (size_t b = 0; b < vCuts1.size(); ++b) {
      const Lsv_Cut_t& C1 = vCuts1[b];
      if (Lsv_SignExceeds(C0.uSign | C1.uSign, k)) continue;
      if (!Lsv_CutMerge(C0, C1, k, Cut, &uMask0, &uMask1)) continue;
      // skip the cut if a cut found earlier is a subset of it
      size_t c;
      for (c = 1; c < vCuts.size(); ++c)
        if (Lsv_CutContains(Cut, vCuts[c])) break;
      if (c < vCuts.size()) continue;
      // remove the cuts found earlier that are supersets of it
      size_t w = 1;
      for (c = 1; c < vCuts.size(); ++c)
        if (!Lsv_CutContains(vCuts[c], Cut)) vCuts[w++] = vCuts[c];
      vCuts.resize(w);
      uint64_t t0 = Lsv_TruthExpand(C0.uTruth, C0.nLeaves, uMask0, Cut.nLeaves);
      uint64_t t1 = Lsv_TruthExpand(C1.uTruth, C1.nLeaves, uMask1, Cut.nLeaves);
      if (fCompl0) t0 = ~t0;
      if (fCompl1) t1 = ~t1;
      Cut.uTruth = t0 & t1 & Lsv_TruthMask(Cut.nLeaves);
      vCuts.push_back(Cut);
    }
  }
}

// Builds the BDD of a truth table over variables iVar, ..., nVars - 1,
// where variable iVar is the most significant bit of the index.
static DdNode* Lsv_TruthToBdd_rec(DdManager* dd, uint64_t uTruth, int iVar,
                                  int nVars) {
  int nBits = 1 << (nVars - iVar);
  uint64_t uMask = nBits == 64 ? ~(uint64_t)0 : ((uint64_t)1 << nBits) - 1;
  uTruth &= uMask;
  if (uTruth == 0) return Cudd_ReadLogicZero(dd);
  if (uTruth == uMask) return Cudd_ReadOne(dd);
  int nHalf = nBits >> 1;
  DdNode* bElse = Lsv_TruthToBdd_rec(
      dd, uTruth & (((uint64_t)1 << nHalf) - 1), iVar + 1, nVars);
  Cudd_Ref(bElse);
  DdNode* bThen = Lsv_TruthToBdd_rec(dd, uTruth >> nHalf, iVar + 1, nVars);
  Cudd_Ref(bThen);
  DdNode* bRes = Cudd_bddIte(dd, Cudd_bddIthVar(dd, iVar), bThen, bElse);
  Cudd_Ref(bRes);
  Cudd_RecursiveDeref(dd, bElse);
  Cudd_RecursiveDeref(dd, bThen);
  Cudd_Deref(bRes);
  return bRes;
}

static int Lsv_TruthBddSize(DdManager* dd, uint64_t uTruth, int nVars) {
  DdNode* bFunc = Lsv_TruthToBdd_rec(dd, uTruth, 0, nVars);
  Cudd_Ref(bFunc);
  int nSize = Cudd_DagSize(bFunc);
  Cudd_RecursiveDeref(dd, bFunc);
  return nSize;
}

// Enumerates the k-feasible cuts of every AND node and prints, for each cut,
// its truth table (fBdd = 0) or the size of its BDD (fBdd = 1). If IdOnly is
// not negative, only the cuts of that node are printed.
static void Lsv_NtkPrintCuts(Abc_Ntk_t* pNtk, int k, int fBdd, int IdOnly,
                             int fStats) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<Lsv_CutVec_t> vCuts(nObjs);
  std::vector<int> vRefs(nObjs, 0);
  // BDD sizes already computed: vSizes[number of leaves][truth table]
  std::unordered_map<uint64_t, int> vSizes[LSV_CUT_MAX + 1];
  int pCounts[LSV_CUT_MAX + 1] = {0};
  int nNodes = 0, nCuts = 0, nCutsMax = 0, IdMax = -1;
  abctime clk = Abc_Clock();
  DdManager* dd = NULL;
  Abc_Obj_t* pObj;
  int i;
  if (fBdd) {
    dd = Cudd_Init(LSV_CUT_MAX, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
    Cudd_AutodynDisable(dd);
  }
  Abc_NtkForEachObj(pNtk, pObj, i) {
    vRefs[Abc_ObjId(pObj)] = Abc_ObjFanoutNum(pObj);
  }
  Abc_NtkForEachCi(pNtk, pObj, i) {
    vCuts[Abc_ObjId(pObj)].push_back(Lsv_CutUnit(Abc_ObjId(pObj)));
  }
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int Id = Abc_ObjId(pObj);
    int Id0 = Abc_ObjFaninId0(pObj);
    int Id1 = Abc_ObjFaninId1(pObj);
    Lsv_NodeCuts(pObj, k, vCuts[Id0], vCuts[Id1], vCuts[Id]);
    if (IdOnly < 0 || IdOnly == Id) {
      for (size_t c = 0; c < vCuts[Id].size(); ++c) {
        const Lsv_Cut_t& Cut = vCuts[Id][c];
        printf("%d:", Id);
        for (int j = 0; j < Cut.nLeaves; ++j) printf(" %d", Cut.pLeaves[j]);
        if (fBdd) {
          int& nSize = vSizes[Cut.nLeaves][Cut.uTruth];
          if (nSize == 0) nSize = Lsv_TruthBddSize(dd, Cut.uTruth, Cut.nLeaves);
          printf(": %d\n", nSize);
        } else {
          printf(": %llX\n", (unsigned long long)Cut.uTruth);
        }
        pCounts[Cut.nLeaves]++;
      }
      nNodes++;
      nCuts += (int)vCuts[Id].size();
      if (nCutsMax < (int)vCuts[Id].size()) {
        nCutsMax = (int)vCuts[Id].size();
        IdMax = Id;
      }
      if (IdOnly == Id) break;
    }
    // the cuts of a node are no longer needed once all its fanouts are done
    if (--vRefs[Id0] == 0) Lsv_CutVec_t().swap(vCuts[Id0]);
    if (--vRefs[Id1] == 0) Lsv_CutVec_t().swap(vCuts[Id1]);
    if (vRefs[Id] == 0) Lsv_CutVec_t().swap(vCuts[Id]);
  }
  if (fStats) {
    printf("Nodes = %d.  Cuts = %d.  Max cuts per node = %d", nNodes, nCuts,
           nCutsMax);
    if (IdMax >= 0) printf(" (node %d)", IdMax);
    printf(".\nCuts with 1 to %d leaves:", k);
    for (i = 1; i <= k; ++i) printf(" %d", pCounts[i]);
    printf("\n");
    Abc_PrintTime(1, "Time", Abc_Clock() - clk);
  }
  if (dd) Cudd_Quit(dd);
}

static int Lsv_CommandCut(Abc_Frame_t* pAbc, int argc, char** argv, int fBdd) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, IdOnly = -1, fStats = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "nsh")) != EOF) {
    switch (c) {
      case 'n':
        if (globalUtilOptind >= argc) {
          Abc_Print(-1, "Switch \"-n\" should be followed by a node ID.\n");
          goto usage;
        }
        IdOnly = atoi(argv[globalUtilOptind]);
        globalUtilOptind++;
        if (IdOnly < 0) goto usage;
        break;
      case 's':
        fStats ^= 1;
        break;
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 1) goto usage;
  k = atoi(argv[globalUtilOptind]);
  if (k < 1 || k > LSV_CUT_MAX) {
    Abc_Print(-1, "The cut size k should be between 1 and %d.\n", LSV_CUT_MAX);
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only for AIGs (run \"strash\").\n");
    return 1;
  }
  if (IdOnly >= 0 &&
      (IdOnly >= Abc_NtkObjNumMax(pNtk) || !Abc_NtkObj(pNtk, IdOnly) ||
       !Abc_ObjIsNode(Abc_NtkObj(pNtk, IdOnly)))) {
    Abc_Print(-1, "Object %d is not an internal node of the AIG.\n", IdOnly);
    return 1;
  }
  Lsv_NtkPrintCuts(pNtk, k, fBdd, IdOnly, fStats);
  return 0;

usage:
  Abc_Print(-2, "usage: %s [-n <id>] [-sh] <k>\n",
            fBdd ? "lsv_cut_bddsize" : "lsv_cut_tt");
  Abc_Print(-2,
            "\t          prints the %s of the k-feasible cuts of each node\n",
            fBdd ? "BDD sizes" : "truth tables");
  Abc_Print(-2, "\t<k>     : the maximum number of leaves of a cut (1 to %d)\n",
            LSV_CUT_MAX);
  Abc_Print(-2, "\t-n <id> : prints only the cuts of the node with this ID\n");
  Abc_Print(-2, "\t-s      : toggles printing statistics [default = %s]\n",
            fStats ? "yes" : "no");
  Abc_Print(-2, "\t-h      : print the command usage\n");
  return 1;
}

int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv) {
  return Lsv_CommandCut(pAbc, argc, argv, 0);
}

int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  return Lsv_CommandCut(pAbc, argc, argv, 1);
}

// ---------------------------------------------------------------------------
// KL cuts and their flexibility
//
// For a root v of a KL cut (U, V), the leaves reached from v without passing
// another leaf form an irredundant cut of v with at most k leaves, and U is the
// union of these cuts. Hence every KL cut is the union of nontrivial cuts of
// at most l distinct AND nodes, as computed above.
//
// For an AND node v and a cut C of v, the cone of (v, C) is v together with
// the nodes reached from v through fanins without entering C. The roots and
// the interior of a KL cut are exactly the union of the cones of its own
// (root, cut) pairs, which are consistent: no cone contains a leaf. The pairs
// are sorted by decreasing cone size, and a depth-first search over
// consistent sets of pairs, in increasing order of the pair index, prunes a
// branch when the union so far plus the largest remaining cones is below the
// best size found. It also uses (K4): an interior node that feeds a node
// outside the union (or a PO) needs a later pair rooted at it or containing
// that node (see Search). Every closed candidate is then checked against
// (K1)-(K4) directly.
//
// The flexibility of a maximum KL cut is computed by random simulation first
// and then by SAT on a miter of two copies of the transitive fanout of the
// roots with constant roots (see ComputeFlex). Only the POs in this fanout are
// compared.
// ---------------------------------------------------------------------------

#define LSV_KL_MAX_ROOTS 6

// A nontrivial cut of an AND node with the cone it encloses.
struct Lsv_KlPair_t {
  int Root;
  int nLeaves;
  int pLeaves[LSV_CUT_MAX];  // sorted in ascending order
  int ConeBeg;               // position of the cone in the cone pool
  int ConeSize;
};

// A pair index with a 64-bit signature of the leaves (one bit per leaf).
struct Lsv_KlEntry_t {
  int Idx;
  uint64_t Sig;
};

static inline uint64_t Lsv_KlLeafBit(int Id) {
  return (uint64_t)1 << (((uint64_t)Id * 0x9E3779B97F4A7C15ULL) >> 58);
}

struct Lsv_KlCut_t {
  std::vector<int> vRoots;   // sorted in ascending order
  std::vector<int> vLeaves;  // sorted in ascending order
  int Size;
  bool operator<(const Lsv_KlCut_t& o) const {
    if (vRoots != o.vRoots) return vRoots < o.vRoots;
    return vLeaves < o.vLeaves;
  }
};

class Lsv_KlMan_t {
 public:
  Lsv_KlMan_t(Abc_Ntk_t* pNtk, int k, int l, int fAll, int fVerbose);
  ~Lsv_KlMan_t();
  void Run();

 private:
  unsigned NewStamp();
  void ComputeCuts();
  void ComputePairs();
  int Hopeless(int i);
  int HopelessFrom(int Start);
  void ScanList(const int* pBeg, const int* pEnd, unsigned s, int Limit);
  void ScanEntries(const std::vector<Lsv_KlEntry_t>& vList, int Start,
                   unsigned s, int Limit, uint64_t SigLeaves, int Cap);
  void Search(int Start);
  void TryPair(int i);
  void Evaluate();
  int CheckCut(const std::vector<int>& vRoots, const std::vector<int>& vLeaves);
  int LeafHasFreePath(int Leaf, unsigned s);
  void ComputeFlex(const Lsv_KlCut_t& Cut, std::vector<uint64_t>& vMasks);
  void Simulate();
  void StartSat();
  int SatSolve(const Lsv_KlCut_t& Cut, int u, int Lit);
  void WindowProduce(const Lsv_KlCut_t& Cut, const std::vector<char>& vSeen,
                     std::vector<signed char>& vProd);
  void MiniReset();
  int MiniInput(int Id, int u);
  void MarkDetermined(const Lsv_KlCut_t& Cut);
  int MiniAnd(int a, int b);
  int MiniOr(int a, int b) {
    return Abc_LitNot(MiniAnd(Abc_LitNot(a), Abc_LitNot(b)));
  }
  int MiniXor(int a, int b) {
    return MiniOr(MiniAnd(a, Abc_LitNot(b)), MiniAnd(Abc_LitNot(a), b));
  }
  void MiniCopy(const Lsv_KlCut_t& Cut, int Value, int u,
                std::vector<int>& vPoLits);
  int MiniSatLit(int Lit);

  Abc_Ntk_t* pNtk;
  int k, l, fAll, fVerbose;
  int nObjs;
  std::vector<Lsv_CutVec_t> vCuts;
  std::vector<Abc_Obj_t*> vNodes;  // AND nodes in topological order
  std::vector<Lsv_KlPair_t> vPairs;
  std::vector<int> vConePool;
  std::vector<long long> vPrefix;  // vPrefix[i] = sum of the first i cone sizes
  // pair indices (ascending) by leaf and by number of leaves
  std::vector<std::vector<Lsv_KlEntry_t> > vPairsOfLeaf;
  std::vector<Lsv_KlEntry_t> vPairsOfSize[LSV_CUT_MAX + 1];
  // pair indices (ascending) by root and by node of the cone, stored as
  // vIdx[vOfs[Id]] ... vIdx[vOfs[Id + 1] - 1]
  std::vector<int> vRootOfs, vRootIdx, vInOfs, vInIdx;
  std::vector<unsigned> vTried[LSV_KL_MAX_ROOTS];  // per depth of the search
  unsigned TriedStamp;
  // marks compared with the current stamp
  unsigned Stamp;
  std::vector<unsigned> vMarkA, vMarkB, vMarkC, vMarkD;
  std::vector<int> vStack, vVisited;
  // state of the search
  std::vector<int> vUnion;  // number of chosen cones containing each node
  int nUnion;               // number of nodes in the union of chosen cones
  std::vector<int> vUnionNodes;  // the nodes in the union
  std::vector<char> vIsRoot;
  int pRoots[LSV_KL_MAX_ROOTS];
  int nRoots;
  int pLeaves[LSV_CUT_MAX];
  int nLeaves;
  int Best;
  std::set<std::vector<int> > sSeen;
  std::vector<Lsv_KlCut_t> vBest;
  long long nCandidates;
  // flexibility: random simulation of the network (nWords words per object)
  int nWords;
  std::vector<uint64_t> vSim, vSimT;  // original values, values with forced roots
  std::vector<uint64_t> vTt;          // values of the interior over all leaf values
  std::vector<int> vTopo;             // position of a node in vNodes
  std::vector<int> vDepth, vWinVar;   // windows below the leaves
  std::vector<int> vInner, vTfo;
  std::vector<Abc_Obj_t*> vPos;
  unsigned TfoStamp;                  // vMarkC: TFO of the roots, vMarkD: roots
  // flexibility: SAT on the network, with one variable per object
  bmcg2_sat_solver* pSat;
  std::vector<int> vVarC;
  int nActBase, nMiniBase, nSatVars, fSatUsed, iCut;
  long long nSatCalls, nConstDiffs;
  // flexibility: structurally hashed copies of the TFO of the roots with
  // constant roots; node 0 is the constant 0, and an input node refers to an
  // object outside the TFO (stored in vMiniFan1)
  std::vector<int> vMiniFan0, vMiniFan1, vMiniVar;
  std::unordered_map<unsigned long long, int> hMini;
  std::vector<int> vObj2Mini;
  std::vector<unsigned> vObj2MiniStamp;
  unsigned MiniStamp;
  std::vector<int> vCopyLit;
  std::vector<unsigned> vDetMark;  // objects determined by the leaves
  unsigned DetStamp;
};

Lsv_KlMan_t::~Lsv_KlMan_t() {
  if (pSat) bmcg2_sat_solver_stop(pSat);
}

Lsv_KlMan_t::Lsv_KlMan_t(Abc_Ntk_t* pNtk_, int k_, int l_, int fAll_,
                         int fVerbose_)
    : pNtk(pNtk_), k(k_), l(l_), fAll(fAll_), fVerbose(fVerbose_),
      TriedStamp(0), Stamp(0), nUnion(0), nRoots(0), nLeaves(0), Best(0), nCandidates(0) {
  nObjs = Abc_NtkObjNumMax(pNtk);
  vMarkA.assign(nObjs, 0);
  vMarkB.assign(nObjs, 0);
  vMarkC.assign(nObjs, 0);
  vMarkD.assign(nObjs, 0);
  vUnion.assign(nObjs, 0);
  vIsRoot.assign(nObjs, 0);
  nWords = 16;
  TfoStamp = 0;
  pSat = NULL;
  nActBase = nMiniBase = nSatVars = fSatUsed = iCut = 0;
  nSatCalls = nConstDiffs = 0;
  MiniStamp = 0;
  vTt.assign(nObjs, 0);
  vTopo.assign(nObjs, -1);
  vDepth.assign(nObjs, 0);
  vWinVar.assign(nObjs, -1);
  vVarC.assign(nObjs, -1);
  vObj2Mini.assign(nObjs, 0);
  vObj2MiniStamp.assign(nObjs, 0);
  vCopyLit.assign(nObjs, 0);
  vDetMark.assign(nObjs, 0);
  DetStamp = 0;
}

unsigned Lsv_KlMan_t::NewStamp() {
  if (++Stamp == 0) {
    std::fill(vMarkA.begin(), vMarkA.end(), 0);
    std::fill(vMarkB.begin(), vMarkB.end(), 0);
    std::fill(vMarkC.begin(), vMarkC.end(), 0);
    std::fill(vMarkD.begin(), vMarkD.end(), 0);
    Stamp = 1;
  }
  return Stamp;
}

void Lsv_KlMan_t::ComputeCuts() {
  Abc_Obj_t* pObj;
  int i;
  vCuts.assign(nObjs, Lsv_CutVec_t());
  Abc_NtkForEachCi(pNtk, pObj, i) {
    vCuts[Abc_ObjId(pObj)].push_back(Lsv_CutUnit(Abc_ObjId(pObj)));
  }
  for (size_t n = 0; n < vNodes.size(); ++n) {
    pObj = vNodes[n];
    Lsv_NodeCuts(pObj, k, vCuts[Abc_ObjFaninId0(pObj)],
                 vCuts[Abc_ObjFaninId1(pObj)], vCuts[Abc_ObjId(pObj)]);
  }
}

static bool Lsv_KlPairCompare(const Lsv_KlPair_t& a, const Lsv_KlPair_t& b) {
  if (a.ConeSize != b.ConeSize) return a.ConeSize > b.ConeSize;
  return a.Root < b.Root;
}

void Lsv_KlMan_t::ComputePairs() {
  for (size_t n = 0; n < vNodes.size(); ++n) {
    int Root = Abc_ObjId(vNodes[n]);
    const Lsv_CutVec_t& vRootCuts = vCuts[Root];
    // the first cut of a node is the trivial cut {node}
    for (size_t c = 1; c < vRootCuts.size(); ++c) {
      const Lsv_Cut_t& Cut = vRootCuts[c];
      Lsv_KlPair_t Pair;
      Pair.Root = Root;
      Pair.nLeaves = Cut.nLeaves;
      for (int j = 0; j < Cut.nLeaves; ++j) Pair.pLeaves[j] = Cut.pLeaves[j];
      Pair.ConeBeg = (int)vConePool.size();
      unsigned s = NewStamp();
      for (int j = 0; j < Cut.nLeaves; ++j) vMarkB[Cut.pLeaves[j]] = s;
      vStack.clear();
      vStack.push_back(Root);
      vMarkA[Root] = s;
      while (!vStack.empty()) {
        int Id = vStack.back();
        vStack.pop_back();
        vConePool.push_back(Id);
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, Id);
        assert(Abc_ObjIsNode(pObj));
        for (int f = 0; f < 2; ++f) {
          int F = f ? Abc_ObjFaninId1(pObj) : Abc_ObjFaninId0(pObj);
          if (vMarkB[F] == s || vMarkA[F] == s) continue;
          vMarkA[F] = s;
          vStack.push_back(F);
        }
      }
      Pair.ConeSize = (int)vConePool.size() - Pair.ConeBeg;
      vPairs.push_back(Pair);
    }
  }
  std::sort(vPairs.begin(), vPairs.end(), Lsv_KlPairCompare);
  vPrefix.assign(vPairs.size() + 1, 0);
  for (size_t i = 0; i < vPairs.size(); ++i)
    vPrefix[i + 1] = vPrefix[i] + vPairs[i].ConeSize;
  vPairsOfLeaf.assign(nObjs, std::vector<Lsv_KlEntry_t>());
  for (size_t i = 0; i < vPairs.size(); ++i) {
    const Lsv_KlPair_t& Pair = vPairs[i];
    Lsv_KlEntry_t Entry;
    Entry.Idx = (int)i;
    Entry.Sig = 0;
    for (int j = 0; j < Pair.nLeaves; ++j) Entry.Sig |= Lsv_KlLeafBit(Pair.pLeaves[j]);
    for (int j = 0; j < Pair.nLeaves; ++j)
      vPairsOfLeaf[Pair.pLeaves[j]].push_back(Entry);
    vPairsOfSize[Pair.nLeaves].push_back(Entry);
  }
  vRootOfs.assign(nObjs + 1, 0);
  vInOfs.assign(nObjs + 1, 0);
  for (size_t i = 0; i < vPairs.size(); ++i) {
    const Lsv_KlPair_t& Pair = vPairs[i];
    ++vRootOfs[Pair.Root + 1];
    for (int j = 0; j < Pair.ConeSize; ++j) ++vInOfs[vConePool[Pair.ConeBeg + j] + 1];
  }
  for (int Id = 0; Id < nObjs; ++Id) {
    vRootOfs[Id + 1] += vRootOfs[Id];
    vInOfs[Id + 1] += vInOfs[Id];
  }
  vRootIdx.assign(vPairs.size(), 0);
  vInIdx.assign(vConePool.size(), 0);
  std::vector<int> vRootPos(vRootOfs.begin(), vRootOfs.end() - 1);
  std::vector<int> vInPos(vInOfs.begin(), vInOfs.end() - 1);
  for (size_t i = 0; i < vPairs.size(); ++i) {
    const Lsv_KlPair_t& Pair = vPairs[i];
    vRootIdx[vRootPos[Pair.Root]++] = (int)i;
    for (int j = 0; j < Pair.ConeSize; ++j)
      vInIdx[vInPos[vConePool[Pair.ConeBeg + j]]++] = (int)i;
  }
  for (int d = 0; d < LSV_KL_MAX_ROOTS; ++d)
    vTried[d].assign(vPairs.size(), 0);
}

// Returns 1 if no set of pairs with indices i, i+1, ... added to the current
// choice can reach the best size; the bound only decreases as i grows.
inline int Lsv_KlMan_t::Hopeless(int i) {
  int nPairs = (int)vPairs.size();
  int End = std::min(nPairs, i + l - nRoots);
  return nUnion + (vPrefix[End] - vPrefix[i]) < Best;
}

// Returns the position of the first entry >= Start in an ascending list.
static inline const int* Lsv_KlFirst(const std::vector<int>& vIdx,
                                     const std::vector<int>& vOfs, int Id,
                                     int Start, const int** ppEnd) {
  const int* pBeg = vIdx.empty() ? NULL : &vIdx[0] + vOfs[Id];
  *ppEnd = vIdx.empty() ? NULL : &vIdx[0] + vOfs[Id + 1];
  return std::lower_bound(pBeg, *ppEnd, Start);
}

// Returns the first index i >= Start with Hopeless(i) (or the number of pairs).
int Lsv_KlMan_t::HopelessFrom(int Start) {
  int Lo = Start, Hi = (int)vPairs.size();
  while (Lo < Hi) {
    int Mid = Lo + (Hi - Lo) / 2;
    if (Hopeless(Mid))
      Hi = Mid;
    else
      Lo = Mid + 1;
  }
  return Lo;
}

// Tries the pairs of an ascending list of pair indices below Limit.
void Lsv_KlMan_t::ScanList(const int* pBeg, const int* pEnd, unsigned s,
                           int Limit) {
  std::vector<unsigned>& vTriedHere = vTried[nRoots];
  for (const int* p = pBeg; p < pEnd; ++p) {
    int i = *p;
    if (i >= Limit) break;
    if (vTriedHere[i] == s) continue;
    vTriedHere[i] = s;
    TryPair(i);
  }
}

// Tries the pairs of an ascending list of entries below Limit, skipping the
// pairs whose leaf signature shows more than Cap leaves outside the current
// leaves (each bit of Sig & ~SigLeaves comes from a different such leaf).
void Lsv_KlMan_t::ScanEntries(const std::vector<Lsv_KlEntry_t>& vList, int Start,
                              unsigned s, int Limit, uint64_t SigLeaves,
                              int Cap) {
  std::vector<unsigned>& vTriedHere = vTried[nRoots];
  if (vList.empty()) return;
  const Lsv_KlEntry_t* pEnd = &vList[0] + vList.size();
  const Lsv_KlEntry_t* p = &vList[0];
  int Lo = 0, Hi = (int)vList.size();
  while (Lo < Hi) {
    int Mid = Lo + (Hi - Lo) / 2;
    if (vList[Mid].Idx < Start)
      Lo = Mid + 1;
    else
      Hi = Mid;
  }
  for (p += Lo; p < pEnd; ++p) {
    int i = p->Idx;
    if (i >= Limit) break;
    uint64_t New = p->Sig & ~SigLeaves;
    int c;
    for (c = 0; c <= Cap && New; ++c) New &= New - 1;  // clears Cap + 1 bits
    if (New || c > Cap) continue;  // more than Cap bits were set
    if (vTriedHere[i] == s) continue;
    vTriedHere[i] = s;
    TryPair(i);
  }
}

// The chosen pairs are consistent: no chosen cone contains a leaf, so the
// union of the cones is exactly the set of roots and interior nodes, and a
// node of the union that is not a root is an interior node. (K4) requires such
// a node x to feed only nodes of the union. If x feeds a PO or a node y outside
// the union, a later pair must either make x a root or contain y in its cone.
// Every KL cut arises from its own consistent pairs, added in increasing
// order of the pair index, so only these pairs need to be generated.
void Lsv_KlMan_t::Search(int Start) {
  int nPairs = (int)vPairs.size();
  int Rest = l - nRoots;
  int nOpen = 0, MinCount = -1, DemX = -1, DemY = -1;
  long long Top = vPrefix[std::min(nPairs, Start + std::max(Rest - 1, 0))] -
                  vPrefix[std::min(nPairs, Start)];
  for (size_t q = 0; q < vUnionNodes.size(); ++q) {
    int x = vUnionNodes[q];
    if (vIsRoot[x]) continue;
    Abc_Obj_t* pX = Abc_NtkObj(pNtk, x);
    Abc_Obj_t* pFanout;
    int f, j;
    Abc_ObjForEachFanout(pX, pFanout, f) {
      int y = Abc_ObjId(pFanout);
      int fPo = !Abc_ObjIsNode(pFanout);
      if (!fPo && vUnion[y]) continue;
      ++nOpen;
      if (Rest == 0) return;
      // a later pair: rooted at x, or containing y (which must not be a leaf)
      for (j = 0; j < nLeaves; ++j)
        if (pLeaves[j] == y) fPo = 1;
      const int *pEndX, *pEndY = NULL;
      const int* pX0 = Lsv_KlFirst(vRootIdx, vRootOfs, x, Start, &pEndX);
      const int* pY0 = fPo ? NULL : Lsv_KlFirst(vInIdx, vInOfs, y, Start, &pEndY);
      int First = nPairs;
      if (pX0 < pEndX) First = *pX0;
      if (!fPo && pY0 < pEndY) First = std::min(First, *pY0);
      if (First == nPairs) return;
      if (nUnion + vPairs[First].ConeSize + Top < Best) return;
      int Count = (int)(pEndX - pX0) + (fPo ? 0 : (int)(pEndY - pY0));
      if (MinCount < 0 || Count < MinCount) {
        MinCount = Count;
        DemX = x;
        DemY = fPo ? -1 : y;
      }
    }
  }
  if (nRoots > 0 && nOpen == 0 && nUnion >= Best) Evaluate();
  if (Rest == 0) return;
  if (nRoots == 0) {
    for (int i = Start; i < nPairs && !Hopeless(i); ++i) TryPair(i);
    return;
  }
  unsigned s = ++TriedStamp;
  int Limit = HopelessFrom(Start);
  const int *pBeg, *pEnd;
  if (nOpen > 0 && Rest == 1) {
    // the last pair must satisfy every requirement, in particular this one
    pBeg = Lsv_KlFirst(vRootIdx, vRootOfs, DemX, Start, &pEnd);
    ScanList(pBeg, pEnd, s, Limit);
    if (DemY >= 0) {
      pBeg = Lsv_KlFirst(vInIdx, vInOfs, DemY, Start, &pEnd);
      ScanList(pBeg, pEnd, s, Limit);
    }
    return;
  }
  // A new pair either shares a leaf with the current leaves, or it is
  // disjoint from them and has at most k - nLeaves leaves. The candidates are
  // taken from the lists of the current leaves and of the small cut sizes;
  // vTried keeps a pair from being tried twice at this depth.
  uint64_t SigLeaves = 0;
  for (int j = 0; j < nLeaves; ++j) SigLeaves |= Lsv_KlLeafBit(pLeaves[j]);
  for (int j = 0; j < nLeaves; ++j)
    ScanEntries(vPairsOfLeaf[pLeaves[j]], Start, s, Limit, SigLeaves, k - nLeaves);
  for (int t = 1; t <= k - nLeaves; ++t)
    ScanEntries(vPairsOfSize[t], Start, s, Limit, SigLeaves, k - nLeaves);
}

// Adds pair i to the current choice if the result can still be a KL cut and
// the pairs stay consistent, searches further, and undoes the choice.
void Lsv_KlMan_t::TryPair(int i) {
  const Lsv_KlPair_t& Pair = vPairs[i];
  if (vIsRoot[Pair.Root]) return;
  const int* pCone = &vConePool[Pair.ConeBeg];
  int j, a, b;
  // the new leaves must be outside the chosen cones (this includes the roots)
  for (j = 0; j < Pair.nLeaves; ++j)
    if (vUnion[Pair.pLeaves[j]]) return;
  // the new cone must not contain a current leaf (this includes the new root)
  for (j = 0; j < Pair.ConeSize; ++j)
    for (a = 0; a < nLeaves; ++a)
      if (pCone[j] == pLeaves[a]) return;
  // merge the leaves
  int pNew[LSV_CUT_MAX], nNew = 0;
  a = b = 0;
  while (a < nLeaves || b < Pair.nLeaves) {
    int Next;
    if (b == Pair.nLeaves || (a < nLeaves && pLeaves[a] < Pair.pLeaves[b]))
      Next = pLeaves[a++];
    else if (a == nLeaves || Pair.pLeaves[b] < pLeaves[a])
      Next = Pair.pLeaves[b++];
    else
      Next = pLeaves[a++], ++b;
    if (nNew == k) return;
    pNew[nNew++] = Next;
  }
  // choose the pair
  int pOld[LSV_CUT_MAX], nOld = nLeaves;
  for (j = 0; j < nLeaves; ++j) pOld[j] = pLeaves[j];
  for (j = 0; j < nNew; ++j) pLeaves[j] = pNew[j];
  nLeaves = nNew;
  vIsRoot[Pair.Root] = 1;
  pRoots[nRoots++] = Pair.Root;
  size_t nUnionNodes = vUnionNodes.size();
  for (j = 0; j < Pair.ConeSize; ++j)
    if (vUnion[pCone[j]]++ == 0) {
      ++nUnion;
      vUnionNodes.push_back(pCone[j]);
    }
  Search(i + 1);
  // undo the choice
  for (j = 0; j < Pair.ConeSize; ++j)
    if (--vUnion[pCone[j]] == 0) --nUnion;
  vUnionNodes.resize(nUnionNodes);
  --nRoots;
  vIsRoot[Pair.Root] = 0;
  for (j = 0; j < nOld; ++j) pLeaves[j] = pOld[j];
  nLeaves = nOld;
}

void Lsv_KlMan_t::Evaluate() {
  Lsv_KlCut_t Cut;
  Cut.vRoots.assign(pRoots, pRoots + nRoots);
  std::sort(Cut.vRoots.begin(), Cut.vRoots.end());
  Cut.vLeaves.assign(pLeaves, pLeaves + nLeaves);
  std::vector<int> Key(Cut.vRoots);
  Key.push_back(-1);
  Key.insert(Key.end(), Cut.vLeaves.begin(), Cut.vLeaves.end());
  if (!sSeen.insert(Key).second) return;
  ++nCandidates;
  Cut.Size = CheckCut(Cut.vRoots, Cut.vLeaves);
  if (Cut.Size < 0) return;
  if (fAll) {
    // keep every KL cut; Best stays 0 so that nothing is pruned
    vBest.push_back(Cut);
    return;
  }
  if (Cut.Size < Best) return;
  if (Cut.Size > Best) {
    Best = Cut.Size;
    vBest.clear();
  }
  vBest.push_back(Cut);
}

// Returns 1 if a PI can be reached from the leaf through fanins without
// entering another leaf. The leaves are marked in vMarkB with stamp s.
int Lsv_KlMan_t::LeafHasFreePath(int Leaf, unsigned s) {
  Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, Leaf);
  if (Abc_ObjIsCi(pLeaf)) return 1;
  unsigned t = NewStamp();
  vStack.clear();
  vStack.push_back(Leaf);
  vMarkD[Leaf] = t;
  while (!vStack.empty()) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, vStack.back());
    vStack.pop_back();
    for (int f = 0; f < 2; ++f) {
      int F = f ? Abc_ObjFaninId1(pObj) : Abc_ObjFaninId0(pObj);
      if (vMarkB[F] == s || vMarkD[F] == t) continue;
      vMarkD[F] = t;
      Abc_Obj_t* pFanin = Abc_NtkObj(pNtk, F);
      if (Abc_ObjIsCi(pFanin)) return 1;
      if (Abc_ObjIsNode(pFanin)) vStack.push_back(F);
    }
  }
  return 0;
}

// Checks (K1)-(K4) and returns the size of the KL cut, or -1 if it is not one.
int Lsv_KlMan_t::CheckCut(const std::vector<int>& vRoots,
                          const std::vector<int>& vLeaves) {
  unsigned s = NewStamp();
  size_t i;
  for (i = 0; i < vLeaves.size(); ++i) vMarkB[vLeaves[i]] = s;
  for (i = 0; i < vRoots.size(); ++i) {
    if (vMarkB[vRoots[i]] == s) return -1;
    if (!Abc_ObjIsNode(Abc_NtkObj(pNtk, vRoots[i]))) return -1;
  }
  // traverse from the roots towards the PIs, stopping at the leaves
  vStack.clear();
  vVisited.clear();
  for (i = 0; i < vRoots.size(); ++i) {
    vMarkA[vRoots[i]] = s;
    vStack.push_back(vRoots[i]);
  }
  while (!vStack.empty()) {
    int Id = vStack.back();
    vStack.pop_back();
    vVisited.push_back(Id);
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, Id);
    if (!Abc_ObjIsNode(pObj)) return -1;  // (K2) fails: a PI is not blocked
    for (int f = 0; f < 2; ++f) {
      int F = f ? Abc_ObjFaninId1(pObj) : Abc_ObjFaninId0(pObj);
      if (vMarkB[F] == s) {
        vMarkC[F] = s;  // the leaf is reached
        continue;
      }
      if (vMarkA[F] == s) continue;
      vMarkA[F] = s;
      vStack.push_back(F);
    }
  }
  // (K3): every leaf is reached and has a path to a PI avoiding other leaves
  for (i = 0; i < vLeaves.size(); ++i)
    if (vMarkC[vLeaves[i]] != s) return -1;
  for (i = 0; i < vLeaves.size(); ++i)
    if (!LeafHasFreePath(vLeaves[i], s)) return -1;
  // (K4): the interior nodes only feed interior nodes and roots
  unsigned r = NewStamp();
  for (i = 0; i < vRoots.size(); ++i) vMarkD[vRoots[i]] = r;
  for (i = 0; i < vVisited.size(); ++i) {
    int Id = vVisited[i];
    if (vMarkD[Id] == r) continue;  // a root
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, Id);
    Abc_Obj_t* pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      if (!Abc_ObjIsNode(pFanout)) return -1;
      if (vMarkA[Abc_ObjId(pFanout)] != s) return -1;
    }
  }
  return (int)vVisited.size();
}

// Adds the clauses of Var = Lit0 & Lit1; if Guard >= 0, the clauses only
// hold when the literal Guard is 1.
static void Lsv_SatAddAnd(bmcg2_sat_solver* pSat, int Var, int Lit0, int Lit1,
                          int Guard) {
  int pLits[4], n = 0;
  if (Guard >= 0) pLits[n++] = Abc_LitNot(Guard);
  pLits[n] = Abc_Var2Lit(Var, 1);
  pLits[n + 1] = Lit0;
  bmcg2_sat_solver_addclause(pSat, pLits, n + 2);
  pLits[n + 1] = Lit1;
  bmcg2_sat_solver_addclause(pSat, pLits, n + 2);
  pLits[n] = Abc_Var2Lit(Var, 0);
  pLits[n + 1] = Abc_LitNot(Lit0);
  pLits[n + 2] = Abc_LitNot(Lit1);
  bmcg2_sat_solver_addclause(pSat, pLits, n + 3);
}

static inline uint64_t Lsv_KlRandom(uint64_t* pState) {
  // xorshift64*
  uint64_t x = *pState;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  *pState = x;
  return x * 0x2545F4914F6CDD1DULL;
}

// Simulates the network on nWords * 64 random input patterns.
void Lsv_KlMan_t::Simulate() {
  vSim.assign((size_t)nObjs * nWords, 0);
  vSimT.assign((size_t)nObjs * nWords, 0);
  uint64_t State = 0x9E3779B97F4A7C15ULL;
  Abc_Obj_t* pObj;
  int i, w;
  uint64_t* p = &vSim[(size_t)Abc_ObjId(Abc_AigConst1(pNtk)) * nWords];
  for (w = 0; w < nWords; ++w) p[w] = ~(uint64_t)0;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    p = &vSim[(size_t)Abc_ObjId(pObj) * nWords];
    for (w = 0; w < nWords; ++w) p[w] = Lsv_KlRandom(&State);
  }
  for (size_t c = 0; c < vNodes.size(); ++c) {
    pObj = vNodes[c];
    p = &vSim[(size_t)Abc_ObjId(pObj) * nWords];
    const uint64_t* p0 = &vSim[(size_t)Abc_ObjFaninId0(pObj) * nWords];
    const uint64_t* p1 = &vSim[(size_t)Abc_ObjFaninId1(pObj) * nWords];
    uint64_t m0 = Abc_ObjFaninC0(pObj) ? ~(uint64_t)0 : 0;
    uint64_t m1 = Abc_ObjFaninC1(pObj) ? ~(uint64_t)0 : 0;
    for (w = 0; w < nWords; ++w) p[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
  }
}

// Creates the solver (Glucose, incremental, without variable elimination)
// with the CNF of the whole network. The variables after the network are the
// activation variables of the KL cuts, one per cut, followed by the variables
// of the hashed copies of the current cut.
void Lsv_KlMan_t::StartSat() {
  pSat = bmcg2_sat_solver_start();
  Abc_Obj_t* pObj;
  int i, nVars = 0;
  int Const = Abc_ObjId(Abc_AigConst1(pNtk));
  vVarC[Const] = nVars++;
  Abc_NtkForEachCi(pNtk, pObj, i) vVarC[Abc_ObjId(pObj)] = nVars++;
  for (size_t c = 0; c < vNodes.size(); ++c)
    vVarC[Abc_ObjId(vNodes[c])] = nVars++;
  int Lit = Abc_Var2Lit(vVarC[Const], 0);
  bmcg2_sat_solver_addclause(pSat, &Lit, 1);
  for (size_t c = 0; c < vNodes.size(); ++c) {
    pObj = vNodes[c];
    Lsv_SatAddAnd(pSat, vVarC[Abc_ObjId(pObj)],
                  Abc_Var2Lit(vVarC[Abc_ObjFaninId0(pObj)], Abc_ObjFaninC0(pObj)),
                  Abc_Var2Lit(vVarC[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC1(pObj)),
                  -1);
  }
  nActBase = nVars;
  nMiniBase = nSatVars = nVars + (int)vBest.size();
}

// Returns 1 if the leaves can take value u (and, if Lit >= 0, the literal Lit
// of the hashed copies can be 1 at the same time). The clauses of the hashed
// copies are guarded by the activation variable of the current KL cut, which
// is assumed only in the questions about this cut and switched off for good
// afterwards; everything learned about the network itself is kept.
int Lsv_KlMan_t::SatSolve(const Lsv_KlCut_t& Cut, int u, int Lit) {
  int n = (int)Cut.vLeaves.size();
  int pAssump[LSV_CUT_MAX + 2];
  if (!pSat) StartSat();
  for (int i = 0; i < n; ++i)
    pAssump[i] = Abc_Var2Lit(vVarC[Cut.vLeaves[i]], !((u >> (n - 1 - i)) & 1));
  int nAssump = n;
  if (Lit >= 0) {
    fSatUsed = 1;
    pAssump[nAssump++] = MiniSatLit(Lit);
    pAssump[nAssump++] = Abc_Var2Lit(nActBase + iCut, 0);
  }
  ++nSatCalls;
  bmcg2_sat_solver_set_nvars(pSat, nSatVars);
  int Status = bmcg2_sat_solver_solve(pSat, pAssump, nAssump);
  assert(Status != 0);
  return Status == 1;
}

void Lsv_KlMan_t::MiniReset() {
  vMiniFan0.assign(1, -1);
  vMiniFan1.assign(1, -1);
  vMiniVar.assign(1, -1);
  hMini.clear();
  ++MiniStamp;
}

// Returns the literal of an object outside the TFO in the hashed copies for
// leaf value u: a constant if the leaves determine the object, an input
// otherwise.
int Lsv_KlMan_t::MiniInput(int Id, int u) {
  if (Abc_AigNodeIsConst(Abc_NtkObj(pNtk, Id))) return 1;
  if (vDetMark[Id] == DetStamp) return (int)((vTt[Id] >> u) & 1);
  if (vObj2MiniStamp[Id] == MiniStamp) return vObj2Mini[Id];
  int Lit = 2 * (int)vMiniFan0.size();
  vMiniFan0.push_back(-1);
  vMiniFan1.push_back(Id);
  vMiniVar.push_back(-1);
  vObj2MiniStamp[Id] = MiniStamp;
  vObj2Mini[Id] = Lit;
  return Lit;
}

int Lsv_KlMan_t::MiniAnd(int a, int b) {
  if (a > b) std::swap(a, b);
  if (a == 0) return 0;
  if (a == 1) return b;
  if (a == b) return a;
  if ((a ^ 1) == b) return 0;
  unsigned long long Key = ((unsigned long long)a << 32) | (unsigned)b;
  std::unordered_map<unsigned long long, int>::iterator it = hMini.find(Key);
  if (it != hMini.end()) return it->second;
  int Lit = 2 * (int)vMiniFan0.size();
  vMiniFan0.push_back(a);
  vMiniFan1.push_back(b);
  vMiniVar.push_back(-1);
  hMini[Key] = Lit;
  return Lit;
}

// Marks the nodes outside the TFO of the roots that the leaves determine
// (every fanin is a leaf or such a node) and computes their values over all
// leaf values in vTt; the leaves themselves are marked too.
void Lsv_KlMan_t::MarkDetermined(const Lsv_KlCut_t& Cut) {
  ++DetStamp;
  int Min = (int)vNodes.size();
  for (size_t i = 0; i < Cut.vLeaves.size(); ++i) {
    int Leaf = Cut.vLeaves[i];
    if (vMarkC[Leaf] == TfoStamp) continue;
    vDetMark[Leaf] = DetStamp;
    if (vTopo[Leaf] >= 0) Min = std::min(Min, vTopo[Leaf]);
    else Min = 0;
  }
  for (size_t c = (size_t)Min; c < vNodes.size(); ++c) {
    Abc_Obj_t* pObj = vNodes[c];
    int Id = Abc_ObjId(pObj);
    int Id0 = Abc_ObjFaninId0(pObj), Id1 = Abc_ObjFaninId1(pObj);
    if (vMarkC[Id] == TfoStamp || vDetMark[Id0] != DetStamp ||
        vDetMark[Id1] != DetStamp)
      continue;
    vDetMark[Id] = DetStamp;
    uint64_t t0 = vTt[Id0], t1 = vTt[Id1];
    vTt[Id] = (Abc_ObjFaninC0(pObj) ? ~t0 : t0) & (Abc_ObjFaninC1(pObj) ? ~t1 : t1);
  }
}

// Copies the TFO of the roots with the roots set to the constant Value and the
// objects determined by the leaves set to their values under leaf value u,
// and returns the literals of the POs in the TFO.
void Lsv_KlMan_t::MiniCopy(const Lsv_KlCut_t& Cut, int Value, int u,
                           std::vector<int>& vPoLits) {
  int m = (int)Cut.vRoots.size();
  for (int i = 0; i < m; ++i)
    vCopyLit[Cut.vRoots[i]] = (Value >> (m - 1 - i)) & 1;
  for (size_t c = 0; c < vTfo.size(); ++c) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, vTfo[c]);
    int Id0 = Abc_ObjFaninId0(pObj), Id1 = Abc_ObjFaninId1(pObj);
    int L0 = vMarkC[Id0] == TfoStamp ? vCopyLit[Id0] : MiniInput(Id0, u);
    int L1 = vMarkC[Id1] == TfoStamp ? vCopyLit[Id1] : MiniInput(Id1, u);
    vCopyLit[vTfo[c]] = MiniAnd(Abc_LitNotCond(L0, Abc_ObjFaninC0(pObj)),
                                Abc_LitNotCond(L1, Abc_ObjFaninC1(pObj)));
  }
  vPoLits.clear();
  for (size_t c = 0; c < vPos.size(); ++c)
    vPoLits.push_back(Abc_LitNotCond(vCopyLit[Abc_ObjFaninId0(vPos[c])],
                                     Abc_ObjFaninC0(vPos[c])));
}

// Returns the solver literal of a literal of the hashed copies, adding the
// clauses of its cone to the solver when needed.
int Lsv_KlMan_t::MiniSatLit(int Lit) {
  int Node = Abc_Lit2Var(Lit);
  assert(Node > 0);
  vStack.clear();
  vStack.push_back(Node);
  while (!vStack.empty()) {
    int x = vStack.back();
    if (vMiniVar[x] >= 0) {
      vStack.pop_back();
      continue;
    }
    if (vMiniFan0[x] < 0) {  // an object outside the TFO
      vMiniVar[x] = vVarC[vMiniFan1[x]];
      vStack.pop_back();
      continue;
    }
    int x0 = Abc_Lit2Var(vMiniFan0[x]), x1 = Abc_Lit2Var(vMiniFan1[x]);
    if (vMiniVar[x0] < 0) {
      vStack.push_back(x0);
      continue;
    }
    if (vMiniVar[x1] < 0) {
      vStack.push_back(x1);
      continue;
    }
    int Var = nSatVars++;
    Lsv_SatAddAnd(pSat, Var,
                  Abc_Var2Lit(vMiniVar[x0], Abc_LitIsCompl(vMiniFan0[x])),
                  Abc_Var2Lit(vMiniVar[x1], Abc_LitIsCompl(vMiniFan1[x])),
                  Abc_Var2Lit(nActBase + iCut, 0));
    vMiniVar[x] = Var;
    vStack.pop_back();
  }
  return Abc_Var2Lit(vMiniVar[Node], Abc_LitIsCompl(Lit));
}

// Decides for the leaf values not seen in simulation whether they occur,
// using windows of growing depth below the leaves: the nodes deeper than the
// window are free variables, so the window can produce every leaf value the
// network produces. A leaf value the window cannot produce never occurs
// (vProd[u] = 0); when the window is the whole transitive fanin, the answer is
// exact either way (vProd[u] = 1 if it occurs). Otherwise vProd[u] stays -1.
void Lsv_KlMan_t::WindowProduce(const Lsv_KlCut_t& Cut,
                                const std::vector<char>& vSeen,
                                std::vector<signed char>& vProd) {
  int n = (int)Cut.vLeaves.size(), nU = 1 << n;
  std::vector<int> vPending, vWin;
  for (int u = 0; u < nU; ++u)
    if (!vSeen[u]) vPending.push_back(u);
  for (int Depth = 4; !vPending.empty(); Depth *= 2) {
    // the window: breadth-first from the leaves through the fanins
    unsigned s = NewStamp();
    vWin.clear();
    int i, fTruncated = 0;
    for (i = 0; i < n; ++i) {
      vMarkA[Cut.vLeaves[i]] = s;
      vDepth[Cut.vLeaves[i]] = 0;
      vWin.push_back(Cut.vLeaves[i]);
    }
    for (size_t q = 0; q < vWin.size(); ++q) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, vWin[q]);
      if (!Abc_ObjIsNode(pObj)) continue;
      if (vDepth[vWin[q]] == Depth) {
        fTruncated = 1;
        continue;
      }
      for (int f = 0; f < 2; ++f) {
        int F = f ? Abc_ObjFaninId1(pObj) : Abc_ObjFaninId0(pObj);
        if (vMarkA[F] == s) continue;
        vMarkA[F] = s;
        vDepth[F] = vDepth[vWin[q]] + 1;
        vWin.push_back(F);
      }
    }
    // the CNF of the window
    bmcg2_sat_solver* p = bmcg2_sat_solver_start();
    for (size_t q = 0; q < vWin.size(); ++q) vWinVar[vWin[q]] = (int)q;
    bmcg2_sat_solver_set_nvars(p, (int)vWin.size());
    for (size_t q = 0; q < vWin.size(); ++q) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, vWin[q]);
      if (Abc_AigNodeIsConst(pObj)) {
        int Lit = Abc_Var2Lit((int)q, 0);
        bmcg2_sat_solver_addclause(p, &Lit, 1);
        continue;
      }
      if (!Abc_ObjIsNode(pObj) || vDepth[vWin[q]] == Depth) continue;
      Lsv_SatAddAnd(p, (int)q,
                    Abc_Var2Lit(vWinVar[Abc_ObjFaninId0(pObj)], Abc_ObjFaninC0(pObj)),
                    Abc_Var2Lit(vWinVar[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC1(pObj)),
                    -1);
    }
    std::vector<int> vStill;
    for (size_t j = 0; j < vPending.size(); ++j) {
      int u = vPending[j], pAssump[LSV_CUT_MAX];
      for (i = 0; i < n; ++i)
        pAssump[i] = Abc_Var2Lit(vWinVar[Cut.vLeaves[i]], !((u >> (n - 1 - i)) & 1));
      ++nSatCalls;
      int Status = bmcg2_sat_solver_solve(p, pAssump, n);
      assert(Status != 0);
      if (Status == -1)
        vProd[u] = 0;
      else if (!fTruncated)
        vProd[u] = 1;
      else
        vStill.push_back(u);
    }
    bmcg2_sat_solver_stop(p);
    vPending.swap(vStill);
    if (!fTruncated) break;
  }
}

struct Lsv_KlTopoLess_t {
  const std::vector<int>* pTopo;
  bool operator()(int a, int b) const { return (*pTopo)[a] < (*pTopo)[b]; }
};

// Computes the masks of the allowed root values for every leaf value.
//
// The roots are functions of the leaves (K2), so whenever the leaves take
// value u the roots take a fixed value o(u), and b belongs to A(u) iff no input
// pattern with leaf value u makes a PO differ between the network with the
// roots replaced by the constant o(u) and the network with the roots replaced
// by the constant b. Random simulation finds most leaf values that occur and
// most pairs (u, b) with b outside A(u). Leaf values not seen are first
// checked in windows below the leaves (WindowProduce). The remaining questions
// compare two structurally hashed copies of the TFO of the roots, with
// constant roots and with the objects determined by the leaves replaced by
// their values under u; when all compared POs become the same literal, b
// belongs to A(u) without SAT, and otherwise SAT decides.
void Lsv_KlMan_t::ComputeFlex(const Lsv_KlCut_t& Cut,
                              std::vector<uint64_t>& vMasks) {
  int n = (int)Cut.vLeaves.size(), m = (int)Cut.vRoots.size();
  int nU = 1 << n, nValues = 1 << m;
  uint64_t uFull = nValues == 64 ? ~(uint64_t)0 : ((uint64_t)1 << nValues) - 1;
  Abc_Obj_t* pObj;
  int i, u, v, w;
  size_t c;
  // the root values o(u): bit u of a word is the value under leaf value u
  unsigned sI = NewStamp();
  for (i = 0; i < n; ++i) {
    int Leaf = Cut.vLeaves[i];
    vMarkB[Leaf] = sI;
    uint64_t t = 0;
    for (u = 0; u < nU; ++u)
      if ((u >> (n - 1 - i)) & 1) t |= (uint64_t)1 << u;
    vTt[Leaf] = t;
  }
  vInner.clear();
  vStack.clear();
  for (i = 0; i < m; ++i) {
    vMarkA[Cut.vRoots[i]] = sI;
    vStack.push_back(Cut.vRoots[i]);
  }
  while (!vStack.empty()) {
    int Id = vStack.back();
    vStack.pop_back();
    vInner.push_back(Id);
    pObj = Abc_NtkObj(pNtk, Id);
    for (int f = 0; f < 2; ++f) {
      int F = f ? Abc_ObjFaninId1(pObj) : Abc_ObjFaninId0(pObj);
      if (vMarkB[F] == sI || vMarkA[F] == sI) continue;
      vMarkA[F] = sI;
      vStack.push_back(F);
    }
  }
  Lsv_KlTopoLess_t Less;
  Less.pTopo = &vTopo;
  std::sort(vInner.begin(), vInner.end(), Less);
  for (c = 0; c < vInner.size(); ++c) {
    pObj = Abc_NtkObj(pNtk, vInner[c]);
    uint64_t t0 = vTt[Abc_ObjFaninId0(pObj)], t1 = vTt[Abc_ObjFaninId1(pObj)];
    vTt[vInner[c]] = (Abc_ObjFaninC0(pObj) ? ~t0 : t0) &
                     (Abc_ObjFaninC1(pObj) ? ~t1 : t1);
  }
  std::vector<int> vOrig(nU, 0);
  for (u = 0; u < nU; ++u)
    for (i = 0; i < m; ++i)
      vOrig[u] = (vOrig[u] << 1) | (int)((vTt[Cut.vRoots[i]] >> u) & 1);
  // the TFO of the roots (vMarkC), the roots (vMarkD), and the POs in the TFO
  TfoStamp = NewStamp();
  for (i = 0; i < m; ++i) {
    vMarkC[Cut.vRoots[i]] = TfoStamp;
    vMarkD[Cut.vRoots[i]] = TfoStamp;
  }
  vTfo.clear();
  for (c = 0; c < vNodes.size(); ++c) {
    pObj = vNodes[c];
    int Id = Abc_ObjId(pObj);
    if (vMarkC[Id] != TfoStamp && vMarkC[Abc_ObjFaninId0(pObj)] != TfoStamp &&
        vMarkC[Abc_ObjFaninId1(pObj)] != TfoStamp)
      continue;
    vMarkC[Id] = TfoStamp;
    if (vMarkD[Id] != TfoStamp) vTfo.push_back(Id);
  }
  vPos.clear();
  Abc_NtkForEachCo(pNtk, pObj, i) {
    if (vMarkC[Abc_ObjFaninId0(pObj)] == TfoStamp) vPos.push_back(pObj);
  }
  // the simulation patterns with leaf value u
  std::vector<uint64_t> vPat((size_t)nU * nWords);
  std::vector<char> vSeen(nU, 0);
  for (u = 0; u < nU; ++u)
    for (w = 0; w < nWords; ++w) {
      uint64_t M = ~(uint64_t)0;
      for (i = 0; i < n; ++i) {
        uint64_t L = vSim[(size_t)Cut.vLeaves[i] * nWords + w];
        M &= ((u >> (n - 1 - i)) & 1) ? L : ~L;
      }
      vPat[(size_t)u * nWords + w] = M;
      if (M) vSeen[u] = 1;
    }
  // what is known: vAllowed[u] and vDenied[u] are sets of root values
  std::vector<uint64_t> vAllowed(nU, 0), vDenied(nU, 0);
  for (u = 0; u < nU; ++u)
    if (vSeen[u]) vAllowed[u] = (uint64_t)1 << vOrig[u];
  // simulation with the roots set to each constant b
  std::vector<uint64_t> vDiff(nWords);
  for (v = 0; v < nValues; ++v) {
    uint64_t Bit = (uint64_t)1 << v;
    for (u = 0; u < nU; ++u)
      if (vSeen[u] && !((vAllowed[u] | vDenied[u]) & Bit)) break;
    if (u == nU) continue;
    for (i = 0; i < m; ++i) {
      uint64_t Word = ((v >> (m - 1 - i)) & 1) ? ~(uint64_t)0 : 0;
      uint64_t* p = &vSimT[(size_t)Cut.vRoots[i] * nWords];
      for (w = 0; w < nWords; ++w) p[w] = Word;
    }
    for (c = 0; c < vTfo.size(); ++c) {
      pObj = Abc_NtkObj(pNtk, vTfo[c]);
      int Id0 = Abc_ObjFaninId0(pObj), Id1 = Abc_ObjFaninId1(pObj);
      const uint64_t* p0 =
          vMarkC[Id0] == TfoStamp ? &vSimT[(size_t)Id0 * nWords] : &vSim[(size_t)Id0 * nWords];
      const uint64_t* p1 =
          vMarkC[Id1] == TfoStamp ? &vSimT[(size_t)Id1 * nWords] : &vSim[(size_t)Id1 * nWords];
      uint64_t m0 = Abc_ObjFaninC0(pObj) ? ~(uint64_t)0 : 0;
      uint64_t m1 = Abc_ObjFaninC1(pObj) ? ~(uint64_t)0 : 0;
      uint64_t* p = &vSimT[(size_t)vTfo[c] * nWords];
      for (w = 0; w < nWords; ++w) p[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
    }
    std::fill(vDiff.begin(), vDiff.end(), 0);
    for (c = 0; c < vPos.size(); ++c) {
      int Drv = Abc_ObjFaninId0(vPos[c]);
      for (w = 0; w < nWords; ++w)
        vDiff[w] |= vSim[(size_t)Drv * nWords + w] ^ vSimT[(size_t)Drv * nWords + w];
    }
    for (u = 0; u < nU; ++u) {
      if (!vSeen[u] || ((vAllowed[u] | vDenied[u]) & Bit)) continue;
      for (w = 0; w < nWords; ++w)
        if (vPat[(size_t)u * nWords + w] & vDiff[w]) {
          vDenied[u] |= Bit;
          break;
        }
    }
  }
  // the leaf values not seen in simulation: first try to show in a window of
  // the logic below the leaves that they cannot occur
  std::vector<signed char> vProd(nU, -1);
  WindowProduce(Cut, vSeen, vProd);
  // the remaining questions
  int fDet = 0;
  std::vector<int> vCopyA, vCopyB;
  vMasks.assign((size_t)nU, 0);
  for (u = 0; u < nU; ++u) {
    if (!vSeen[u]) {
      if (vProd[u] == 0 || (vProd[u] < 0 && !SatSolve(Cut, u, -1))) {
        vMasks[u] = uFull;  // u is never produced
        continue;
      }
      vAllowed[u] = (uint64_t)1 << vOrig[u];
    }
    int a = vOrig[u], fCopyA = 0;
    for (v = 0; v < nValues; ++v) {
      uint64_t Bit = (uint64_t)1 << v;
      if ((vAllowed[u] | vDenied[u]) & Bit) continue;
      if (!fDet) {
        MarkDetermined(Cut);
        fDet = 1;
      }
      if (!fCopyA) {
        // the SAT clauses of earlier copies stay in the solver until the end
        // of the cut, so only the hash table is cleared here
        MiniReset();
        MiniCopy(Cut, a, u, vCopyA);
        fCopyA = 1;
      }
      MiniCopy(Cut, v, u, vCopyB);
      int Diff = 0;
      for (c = 0; c < vPos.size(); ++c)
        Diff = MiniOr(Diff, MiniXor(vCopyA[c], vCopyB[c]));
      if (Diff == 0) ++nConstDiffs;
      if (Diff == 1 || (Diff != 0 && SatSolve(Cut, u, Diff)))
        vDenied[u] |= Bit;
      else
        vAllowed[u] |= Bit;
    }
    assert((vAllowed[u] & vDenied[u]) == 0);
    assert((vAllowed[u] | vDenied[u]) == uFull);
    vMasks[u] = vAllowed[u];
  }
  if (fSatUsed) {
    // switch off the clauses of this cut; their variables are used again,
    // which is sound because every such clause is satisfied from now on
    int Lit = Abc_Var2Lit(nActBase + iCut, 1);
    bmcg2_sat_solver_addclause(pSat, &Lit, 1);
    nSatVars = nMiniBase;
    fSatUsed = 0;
  }
  ++iCut;
}

void Lsv_KlMan_t::Run() {
  abctime clk = Abc_Clock();
  Vec_Ptr_t* vDfs = Abc_NtkDfs(pNtk, 0);
  Abc_Obj_t* pObj;
  int i;
  Vec_PtrForEachEntry(Abc_Obj_t*, vDfs, pObj, i) {
    vTopo[Abc_ObjId(pObj)] = (int)vNodes.size();
    vNodes.push_back(pObj);
  }
  Vec_PtrFree(vDfs);
  ComputeCuts();
  ComputePairs();
  abctime clkPairs = Abc_Clock();
  Search(0);
  abctime clkSearch = Abc_Clock();
  std::sort(vBest.begin(), vBest.end());
  if (!vBest.empty()) Simulate();
  std::vector<uint64_t> vMasks;
  for (size_t b = 0; b < vBest.size(); ++b) {
    const Lsv_KlCut_t& Cut = vBest[b];
    ComputeFlex(Cut, vMasks);
    for (size_t j = 0; j < Cut.vRoots.size(); ++j)
      printf(j ? " %d" : "%d", Cut.vRoots[j]);
    printf(":");
    for (size_t j = 0; j < Cut.vLeaves.size(); ++j)
      printf(" %d", Cut.vLeaves[j]);
    printf(":");
    for (size_t j = 0; j < vMasks.size(); ++j)
      printf(" %llX", (unsigned long long)vMasks[j]);
    if (fAll) printf("  (size %d)", Cut.Size);
    printf("\n");
  }
  if (fVerbose) {
    printf(
        "Nodes = %d.  Pairs = %d.  Candidates = %lld.  Max size = %d.  "
        "Max cuts = %d.\n",
        (int)vNodes.size(), (int)vPairs.size(), nCandidates, Best,
        (int)vBest.size());
    printf("SAT calls = %lld.  Answered by hashing = %lld.\n", nSatCalls,
           nConstDiffs);
    Abc_PrintTime(1, "Pairs", clkPairs - clk);
    Abc_PrintTime(1, "Search", clkSearch - clkPairs);
    Abc_PrintTime(1, "Flex", Abc_Clock() - clkSearch);
  }
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c, k, l, fAll = 0, fVerbose = 0;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "avh")) != EOF) {
    switch (c) {
      case 'a':
        fAll ^= 1;
        break;
      case 'v':
        fVerbose ^= 1;
        break;
      case 'h':
        goto usage;
      default:
        goto usage;
    }
  }
  if (argc != globalUtilOptind + 2) goto usage;
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > LSV_CUT_MAX) {
    Abc_Print(-1, "The number of leaves k should be between 1 and %d.\n",
              LSV_CUT_MAX);
    return 1;
  }
  if (l < 1 || l > LSV_KL_MAX_ROOTS) {
    Abc_Print(-1, "The number of roots l should be between 1 and %d.\n",
              LSV_KL_MAX_ROOTS);
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only for AIGs (run \"strash\").\n");
    return 1;
  }
  {
    Lsv_KlMan_t Man(pNtk, k, l, fAll, fVerbose);
    Man.Run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-avh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : the maximum number of leaves (1 to %d)\n",
            LSV_CUT_MAX);
  Abc_Print(-2, "\t<l>   : the maximum number of roots (1 to %d)\n",
            LSV_KL_MAX_ROOTS);
  Abc_Print(-2,
            "\t-a    : toggles printing all KL cuts with their sizes "
            "[default = %s]\n",
            fAll ? "yes" : "no");
  Abc_Print(-2, "\t-v    : toggles printing statistics [default = %s]\n",
            fVerbose ? "yes" : "no");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
