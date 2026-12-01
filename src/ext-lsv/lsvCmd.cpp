#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <cstdint>
#include <map>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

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

typedef std::vector<int> Cut;  // sorted leaf IDs
typedef std::vector<Cut> CutList;

static bool Lsv_CutHas(const Cut& cut, int x) {
  for (int leaf : cut)
    if (leaf == x) return true;
  return false;
}

// a inside b
static bool Lsv_CutIsSubset(const Cut& a, const Cut& b) {
  for (int leaf : a)
    if (!Lsv_CutHas(b, leaf)) return false;
  return true;
}

static void Lsv_CutUnion(const Cut& a, const Cut& b, Cut& c) {
  c = a;
  for (int leaf : b)
    if (!Lsv_CutHas(a, leaf)) c.push_back(leaf);
  std::sort(c.begin(), c.end());
}

static void Lsv_CutAdd(CutList& cuts, const Cut& c) {
  // duplicate or dominated
  for (const Cut& old : cuts)
    if (Lsv_CutIsSubset(old, c)) return;
  // dominated by c
  for (int i = cuts.size() - 1; i >= 0; i--)
    if (Lsv_CutIsSubset(c, cuts[i])) cuts.erase(cuts.begin() + i);
  cuts.push_back(c);
}

static std::vector<CutList> Lsv_NtkEnumCuts(Abc_Ntk_t* pNtk, int k) {
  std::vector<CutList> cuts(Abc_NtkObjNumMax(pNtk));
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    cuts[id].push_back({id});
  }
  // topological order
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    cuts[id].push_back({id});
    Cut c;
    for (const Cut& c0 : cuts[Abc_ObjFaninId0(pObj)]) {
      for (const Cut& c1 : cuts[Abc_ObjFaninId1(pObj)]) {
        Lsv_CutUnion(c0, c1, c);
        if ((int)c.size() <= k) Lsv_CutAdd(cuts[id], c);
      }
    }
  }
  return cuts;
}

// variable truth tables
static const uint64_t Lsv_VarTruth[6] = {
    0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0,
    0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000};

static uint64_t Lsv_CutTruth_rec(Abc_Obj_t* pObj,
                                 std::map<int, uint64_t>& tt) {
  int id = Abc_ObjId(pObj);
  if (tt.count(id)) return tt[id];
  uint64_t t0 = Lsv_CutTruth_rec(Abc_ObjFanin0(pObj), tt);
  uint64_t t1 = Lsv_CutTruth_rec(Abc_ObjFanin1(pObj), tt);
  if (Abc_ObjFaninC0(pObj)) t0 = ~t0;
  if (Abc_ObjFaninC1(pObj)) t1 = ~t1;
  tt[id] = t0 & t1;
  return tt[id];
}

static uint64_t Lsv_CutTruth(Abc_Obj_t* pRoot, const Cut& cut) {
  int n = cut.size();
  std::map<int, uint64_t> tt;
  // first leaf = MSB
  for (int i = 0; i < n; i++) tt[cut[i]] = Lsv_VarTruth[n - 1 - i];
  uint64_t truth = Lsv_CutTruth_rec(pRoot, tt);
  // 2^n bits used
  int nRows = 1 << n;
  if (nRows < 64) truth &= (1ULL << nRows) - 1;
  return truth;
}

static DdNode* Lsv_CutBdd_rec(DdManager* dd, Abc_Obj_t* pObj,
                              std::map<int, DdNode*>& bdd) {
  int id = Abc_ObjId(pObj);
  if (bdd.count(id)) return bdd[id];
  DdNode* bdd0 = Lsv_CutBdd_rec(dd, Abc_ObjFanin0(pObj), bdd);
  DdNode* bdd1 = Lsv_CutBdd_rec(dd, Abc_ObjFanin1(pObj), bdd);
  if (Abc_ObjFaninC0(pObj)) bdd0 = Cudd_Not(bdd0);
  if (Abc_ObjFaninC1(pObj)) bdd1 = Cudd_Not(bdd1);
  bdd[id] = Cudd_bddAnd(dd, bdd0, bdd1);
  Cudd_Ref(bdd[id]);
  return bdd[id];
}

static int Lsv_CutBddSize(DdManager* dd, Abc_Obj_t* pRoot, const Cut& cut) {
  int n = cut.size();
  std::map<int, DdNode*> bdd;
  // leaf i = BDD variable i
  for (int i = 0; i < n; i++) {
    bdd[cut[i]] = Cudd_bddIthVar(dd, i);
    Cudd_Ref(bdd[cut[i]]);
  }
  int size = Cudd_DagSize(Lsv_CutBdd_rec(dd, pRoot, bdd));
  for (auto& entry : bdd) Cudd_RecursiveDeref(dd, entry.second);
  return size;
}

static void Lsv_NtkPrintCuts(Abc_Ntk_t* pNtk, int k, int fBdd) {
  std::vector<CutList> cuts = Lsv_NtkEnumCuts(pNtk, k);
  DdManager* dd = NULL;
  if (fBdd) dd = Cudd_Init(k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    for (const Cut& cut : cuts[Abc_ObjId(pObj)]) {
      printf("%d:", Abc_ObjId(pObj));
      for (int leaf : cut) printf(" %d", leaf);
      if (fBdd)
        printf(": %d\n", Lsv_CutBddSize(dd, pObj, cut));
      else
        printf(": %llX\n", (unsigned long long)Lsv_CutTruth(pObj, cut));
    }
  }
  if (fBdd) Cudd_Quit(dd);
}

// fBdd: 0 = truth table, 1 = BDD size
static int Lsv_CommandCut(Abc_Frame_t* pAbc, int argc, char** argv, int fBdd) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int k = 0;
  if (argc == 2) k = atoi(argv[1]);
  if (k < 1 || k > 6) {
    Abc_Print(-2, "usage: %s <k>\n", argv[0]);
    Abc_Print(-2, "\t<k> : the maximum number of leaves in a cut (1 to 6)\n");
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only on AIGs (run \"strash\" first).\n");
    return 1;
  }
  Lsv_NtkPrintCuts(pNtk, k, fBdd);
  return 0;
}

int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv) {
  return Lsv_CommandCut(pAbc, argc, argv, 0);
}

int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  return Lsv_CommandCut(pAbc, argc, argv, 1);
}

// ===========================================================================
// PA2: lsv_kl_flex <k> <l>
//
// A KL cut (U, V) is handled through its inside S = V + interior, i.e. the
// nodes reached from V when the traversal stops at U.  Then
//   - U is exactly the set of fanins of S that are outside S,
//   - a node of S must be a root iff it drives a PO or has a fanout outside
//     S (an "output" of S); any other node of S may be a root as well,
//   - size(U, V) = |S|.
// So the maximum KL cuts are found by searching the largest S that has at
// most k (irredundant) inputs and at most l outputs, and expanding the root
// sets afterwards.  S is assembled from "atoms" (its connected parts); atoms
// are grown from the k-feasible cuts of PA1, as suggested in the handout.
// ===========================================================================

namespace {

const int KL_MAXK = 8;
const int KL_SIM_WORDS = 16;     // 64 random patterns per word
const int KL_CONF_LIMIT = 500;   // conflicts of a first, quick SAT call
const int KL_SIM_ROUNDS = 1024;  // extra simulation rounds for hard queries
const int KL_WINDOW = 8;         // depth of the window of the first SAT calls

struct KlCut {
  uint64_t sig;
  int n;
  int v[KL_MAXK];  // ascending IDs
};

struct KlAtom {
  KlCut U;             // inputs
  std::vector<int> O;  // outputs
  int size;            // number of nodes inside
};

struct KlRegion {  // inside of a maximum KL cut
  KlCut U;
  std::vector<int> O;
  std::vector<int> S;
};

static inline bool Kl_CutHas(const KlCut& c, int x) {
  for (int i = 0; i < c.n; i++)
    if (c.v[i] == x) return true;
  return false;
}

// c = a + b, false if it has more than k leaves
static inline bool Kl_CutUnion(const KlCut& a, const KlCut& b, int k,
                               KlCut& c) {
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    int x;
    if (j == b.n || (i < a.n && a.v[i] < b.v[j])) x = a.v[i++];
    else if (i == a.n || b.v[j] < a.v[i]) x = b.v[j++];
    else { x = a.v[i]; i++; j++; }
    if (n == k) return false;
    c.v[n++] = x;
  }
  c.n = n;
  c.sig = a.sig | b.sig;
  return true;
}

// a inside b
static inline bool Kl_CutIsSubset(const KlCut& a, const KlCut& b) {
  if (a.n > b.n || (a.sig & ~b.sig)) return false;
  int j = 0;
  for (int i = 0; i < a.n; i++) {
    while (j < b.n && b.v[j] < a.v[i]) j++;
    if (j == b.n || b.v[j] != a.v[i]) return false;
  }
  return true;
}

class KlMan {
 public:
  KlMan(Abc_Ntk_t* pNtk, int k, int l) : pNtk(pNtk), K(k), L(l) {}
  void Run();

 private:
  // network
  void ReadNtk();
  void EnumCuts();
  void Simulate();
  uint64_t Rand64();
  bool IsIrredundant(const KlCut& U);
  // atoms
  void EnumAtoms();
  void AtomDfs();
  void AtomExpand(int f);
  bool AtomVisit();
  bool CheckCone(int w, const KlCut& c, int target, std::vector<int>* pNew);
  bool IsOutput(int s) const;
  // combination of atoms
  void Combine();
  void CombineRec(int last, int size, int nOut, int fPrint);
  bool SelectAtom(int idx, KlCut& newU, std::vector<int>& added);
  void Closure(const std::vector<int>& roots, const KlCut& U,
               std::vector<int>& nodes);
  // output
  void PrintRegion(const KlRegion& r);
  void PrintRec(const KlRegion& r, const std::vector<int>& opt, int idx,
                std::vector<int>& V);
  void PrintFlex(const KlCut& U, const std::vector<int>& V);

  Abc_Ntk_t* pNtk;
  int K, L;
  int nObjs;
  std::vector<char> isAnd, drvPo, cmp0, cmp1;  // drvPo: drives a PO
  std::vector<int> fan0, fan1, rank;
  std::vector<int> order;                     // AND nodes, fanins first
  std::vector<std::vector<int> > fo;          // AND fanouts
  std::vector<std::vector<KlCut> > cuts;      // non-trivial cuts of AND nodes

  std::vector<int> mark, mark2;  // traversal IDs
  int markCur, mark2Cur;
  std::vector<char> flag;
  std::vector<int> varC, varD, varE, varS;  // SAT variables
  std::vector<int> slot;
  std::vector<uint64_t> sim;  // random simulation of the network
  uint64_t rndState;

  // atom search
  std::vector<char> inS;
  std::vector<int> sNodes, roots, accepted, coneStack;
  KlCut curU;
  int seedRank;
  std::unordered_set<std::string> seen;
  std::vector<KlAtom> atoms;
  int maxAtom;

  // combination
  std::vector<std::vector<int> > byLeaf, byMaxCount;
  std::vector<int> sel;
  std::vector<char> inSel;
  KlCut selU;
  int best;
};

void KlMan::ReadNtk() {
  Abc_Obj_t* pObj;
  int i;
  nObjs = Abc_NtkObjNumMax(pNtk);
  isAnd.assign(nObjs, 0);
  drvPo.assign(nObjs, 0);
  cmp0.assign(nObjs, 0);
  cmp1.assign(nObjs, 0);
  fan0.assign(nObjs, -1);
  fan1.assign(nObjs, -1);
  rank.assign(nObjs, -1);
  fo.assign(nObjs, std::vector<int>());
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    isAnd[id] = 1;
    fan0[id] = Abc_ObjFaninId0(pObj);
    fan1[id] = Abc_ObjFaninId1(pObj);
    cmp0[id] = Abc_ObjFaninC0(pObj);
    cmp1[id] = Abc_ObjFaninC1(pObj);
  }
  Abc_NtkForEachCo(pNtk, pObj, i) {
    drvPo[Abc_ObjFaninId0(pObj)] = 1;
  }
  // topological order of the AND nodes (does not rely on the ID order)
  std::vector<char> state(nObjs, 0);
  std::vector<int> stack;
  for (int id = 0; id < nObjs; id++) {
    if (!isAnd[id] || state[id]) continue;
    stack.push_back(id);
    while (!stack.empty()) {
      int x = stack.back();
      if (state[x] == 2) { stack.pop_back(); continue; }
      if (state[x] == 0) {
        state[x] = 1;
        if (isAnd[fan0[x]] && !state[fan0[x]]) stack.push_back(fan0[x]);
        if (isAnd[fan1[x]] && !state[fan1[x]]) stack.push_back(fan1[x]);
      } else {
        state[x] = 2;
        rank[x] = order.size();
        order.push_back(x);
        stack.pop_back();
      }
    }
  }
  for (int x : order) {
    fo[fan0[x]].push_back(x);
    fo[fan1[x]].push_back(x);
  }
  mark.assign(nObjs, 0);
  mark2.assign(nObjs, 0);
  markCur = mark2Cur = 0;
  flag.assign(nObjs, 0);
  inS.assign(nObjs, 0);
  inSel.assign(nObjs, 0);
  varC.assign(nObjs, -1);
  varD.assign(nObjs, -1);
  varE.assign(nObjs, -1);
  varS.assign(nObjs, -1);
  slot.assign(nObjs, -1);
  rndState = 0x9E3779B97F4A7C15ULL;
}

// pseudo-random numbers (splitmix64)
uint64_t KlMan::Rand64() {
  uint64_t z = (rndState += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

// simulates the network on random PI patterns
void KlMan::Simulate() {
  const int W = KL_SIM_WORDS;
  sim.assign((size_t)nObjs * W, 0);
  for (int id = 0; id < nObjs; id++) {
    if (isAnd[id]) continue;
    for (int w = 0; w < W; w++) sim[(size_t)id * W + w] = Rand64();
  }
  for (int x : order) {
    uint64_t m0 = cmp0[x] ? ~0ULL : 0ULL, m1 = cmp1[x] ? ~0ULL : 0ULL;
    for (int w = 0; w < W; w++)
      sim[(size_t)x * W + w] = (sim[(size_t)fan0[x] * W + w] ^ m0) &
                               (sim[(size_t)fan1[x] * W + w] ^ m1);
  }
}

// irredundant k-feasible cuts of every node (same procedure as PA1)
void KlMan::EnumCuts() {
  std::vector<std::vector<KlCut> > all(nObjs);
  for (int id = 0; id < nObjs; id++) {
    KlCut t;
    t.n = 1;
    t.v[0] = id;
    t.sig = 1ULL << (id & 63);
    all[id].push_back(t);  // trivial cut first
  }
  std::vector<int> nRefs(nObjs, 0);
  for (int x : order) { nRefs[fan0[x]]++; nRefs[fan1[x]]++; }
  cuts.assign(nObjs, std::vector<KlCut>());
  KlCut c;
  for (int x : order) {
    std::vector<KlCut>& list = all[x];
    const std::vector<KlCut>& l0 = all[fan0[x]];
    const std::vector<KlCut>& l1 = all[fan1[x]];
    for (size_t a = 0; a < l0.size(); a++) {
      for (size_t b = 0; b < l1.size(); b++) {
        if (!Kl_CutUnion(l0[a], l1[b], K, c)) continue;
        bool fDominated = false;
        for (size_t i = 1; i < list.size() && !fDominated; i++)
          fDominated = Kl_CutIsSubset(list[i], c);
        if (fDominated) continue;
        size_t n = 1;
        for (size_t i = 1; i < list.size(); i++)
          if (!Kl_CutIsSubset(c, list[i])) list[n++] = list[i];
        list.resize(n);
        list.push_back(c);
      }
    }
    cuts[x].assign(list.begin() + 1, list.end());
    // the merged lists of the fanins are not needed any more
    if (--nRefs[fan0[x]] == 0) std::vector<KlCut>().swap(all[fan0[x]]);
    if (--nRefs[fan1[x]] == 0) std::vector<KlCut>().swap(all[fan1[x]]);
  }
}

// (K3) every leaf has a path to a PI that avoids the other leaves
bool KlMan::IsIrredundant(const KlCut& U) {
  std::vector<int> stack;
  for (int i = 0; i < U.n; i++) {
    int u = U.v[i];
    if (!isAnd[u]) continue;
    ++markCur;
    stack.clear();
    stack.push_back(u);
    mark[u] = markCur;
    bool fFound = false;
    while (!stack.empty() && !fFound) {
      int x = stack.back();
      stack.pop_back();
      for (int j = 0; j < 2 && !fFound; j++) {
        int f = j ? fan1[x] : fan0[x];
        if (mark[f] == markCur || Kl_CutHas(U, f)) continue;
        if (!isAnd[f]) fFound = true;
        mark[f] = markCur;
        stack.push_back(f);
      }
    }
    if (!fFound) return false;
  }
  return true;
}

bool KlMan::IsOutput(int s) const {
  if (drvPo[s] || fo[s].empty()) return true;
  for (int f : fo[s])
    if (!inS[f]) return true;
  return false;
}

// Checks whether node w with cut c can be added as a new root to the current
// (curU, S): the cone of w must contain the node "target" (a fanout of S, so
// the cone overlaps S), must not contain a current leaf or a current root,
// and c must not contain a node of S.
bool KlMan::CheckCone(int w, const KlCut& c, int target,
                      std::vector<int>* pNew) {
  for (int i = 0; i < c.n; i++)
    if (inS[c.v[i]]) return false;
  if (Kl_CutHas(curU, w)) return false;
  ++markCur;
  std::vector<int>& stack = coneStack;
  stack.clear();
  stack.push_back(w);
  mark[w] = markCur;
  while (!stack.empty()) {
    int x = stack.back();
    stack.pop_back();
    if (inS[x]) {
      for (int r : roots)
        if (r == x) return false;
    } else if (pNew) {
      pNew->push_back(x);
    }
    for (int j = 0; j < 2; j++) {
      int f = j ? fan1[x] : fan0[x];
      if (mark[f] == markCur || Kl_CutHas(c, f)) continue;
      if (!isAnd[f] || Kl_CutHas(curU, f)) return false;
      mark[f] = markCur;
      stack.push_back(f);
    }
  }
  return mark[target] == markCur;
}

// Tries every new root whose cone contains node f (a fanout of a node of S).
void KlMan::AtomExpand(int f) {
  struct Cand {
    int w;
    std::vector<int> cutIds;
  };
  std::vector<Cand> cands;
  std::vector<int> queue(1, f);
  KlCut newU;
  ++mark2Cur;
  mark2[f] = mark2Cur;
  for (size_t q = 0; q < queue.size(); q++) {
    int w = queue[q];
    Cand cd;
    cd.w = w;
    for (size_t i = 0; i < cuts[w].size(); i++)
      if (Kl_CutUnion(curU, cuts[w][i], K, newU) &&
          CheckCone(w, cuts[w][i], f, NULL))
        cd.cutIds.push_back(i);
    // a node above w can only qualify if w does
    if (cd.cutIds.empty()) continue;
    cands.push_back(cd);
    for (int g : fo[w])
      if (!inS[g] && mark2[g] != mark2Cur && rank[g] < seedRank) {
        mark2[g] = mark2Cur;
        queue.push_back(g);
      }
  }
  KlCut oldU = curU;
  std::vector<int> added;
  for (size_t i = 0; i < cands.size(); i++) {
    int w = cands[i].w;
    for (size_t j = 0; j < cands[i].cutIds.size(); j++) {
      const KlCut& c = cuts[w][cands[i].cutIds[j]];
      Kl_CutUnion(oldU, c, K, newU);
      added.clear();
      CheckCone(w, c, f, &added);
      // with the last output used up, only a largest atom is useful
      if ((int)(roots.size() + accepted.size()) + 1 == L &&
          (int)(sNodes.size() + added.size()) < maxAtom)
        continue;
      for (int x : added) { inS[x] = 1; sNodes.push_back(x); }
      roots.push_back(w);
      curU = newU;
      if (IsIrredundant(curU) && AtomVisit()) AtomDfs();
      curU = oldU;
      roots.pop_back();
      for (int x : added) inS[x] = 0;
      sNodes.resize(sNodes.size() - added.size());
    }
  }
}

// each (leaves, roots, accepted outputs) state is expanded once
bool KlMan::AtomVisit() {
  std::vector<int> r(roots), a(accepted);
  std::sort(r.begin(), r.end());
  std::sort(a.begin(), a.end());
  std::string key;
  key.push_back((char)curU.n);
  key.push_back((char)r.size());
  key.append((const char*)curU.v, sizeof(int) * curU.n);
  key.append((const char*)&r[0], sizeof(int) * r.size());
  if (!a.empty()) key.append((const char*)&a[0], sizeof(int) * a.size());
  return seen.insert(key).second;
}

// State: S is the union of the cones of "roots" (curU = their leaves).  A
// node of S with a fanout outside S (or driving a PO) is an output; every
// output that is not a root is either accepted as a final output or must be
// absorbed by the cone of a new root.  At most L outputs are allowed.
void KlMan::AtomDfs() {
  std::vector<int> open;  // outputs that are neither roots nor accepted
  for (int s : sNodes) {
    bool fOut = IsOutput(s);
    bool fKnown = false;
    for (size_t i = 0; i < roots.size() && !fKnown; i++)
      fKnown = (roots[i] == s);
    for (size_t i = 0; i < accepted.size() && !fKnown; i++) {
      if (accepted[i] != s) continue;
      if (!fOut) return;  // absorbed: this S is found without accepting s
      fKnown = true;
    }
    if (fOut && !fKnown) open.push_back(s);
  }
  int nBudget = L - (int)roots.size() - (int)accepted.size();
  // outputs that can never be absorbed are accepted at once
  size_t nAccOld = accepted.size();
  size_t nOpen = 0;
  for (int s : open) {
    bool fFixed = drvPo[s];
    for (size_t i = 0; i < fo[s].size() && !fFixed; i++) {
      int f = fo[s][i];
      fFixed = !inS[f] && (rank[f] > seedRank || Kl_CutHas(curU, f));
    }
    if (fFixed) accepted.push_back(s);
    else open[nOpen++] = s;
  }
  open.resize(nOpen);
  nBudget -= accepted.size() - nAccOld;
  if (nBudget < 0 || (nBudget == 0 && !open.empty()) ||
      (accepted.size() > nAccOld && !AtomVisit())) {
    accepted.resize(nAccOld);
    return;
  }
  if (open.empty()) {
    // all outputs are final: S is an atom.  An atom that already has L
    // outputs cannot be combined with another one, so it is only useful if
    // it is at least as large as the largest atom.
    if (nBudget > 0 || (int)sNodes.size() >= maxAtom) {
      KlAtom a;
      a.U = curU;
      a.O = roots;
      a.O.insert(a.O.end(), accepted.begin(), accepted.end());
      std::sort(a.O.begin(), a.O.end());
      a.size = sNodes.size();
      atoms.push_back(a);
      if (a.size > maxAtom) maxAtom = a.size;
    }
    // larger atoms continue above an accepted output
    if (nBudget > 0) {
      std::vector<int> acc(accepted);
      for (int s : acc)
        for (int f : fo[s])
          if (!inS[f] && rank[f] < seedRank) AtomExpand(f);
    }
  } else {
    // decide the first open output: keep it as an output ...
    int s = open[0], f = -1;
    for (size_t i = 0; i < fo[s].size() && f < 0; i++)
      if (!inS[fo[s][i]]) f = fo[s][i];
    if (nBudget > 1 || (int)sNodes.size() >= maxAtom) {
      accepted.push_back(s);
      if (AtomVisit()) AtomDfs();
      accepted.pop_back();
    }
    // ... or absorb its fanout f by a new root
    AtomExpand(f);
  }
  accepted.resize(nAccOld);
}

void KlMan::EnumAtoms() {
  maxAtom = 0;
  for (int v : order) {
    seen.clear();
    seedRank = rank[v];
    for (size_t i = 0; i < cuts[v].size(); i++) {
      curU = cuts[v][i];
      Closure(std::vector<int>(1, v), curU, sNodes);
      for (int x : sNodes) inS[x] = 1;
      roots.assign(1, v);
      accepted.clear();
      if (IsIrredundant(curU)) AtomDfs();
      for (int x : sNodes) inS[x] = 0;
    }
  }
  sNodes.clear();
  roots.clear();
}

// nodes reached from the roots when the traversal stops at U
void KlMan::Closure(const std::vector<int>& vRoots, const KlCut& U,
                    std::vector<int>& nodes) {
  nodes.clear();
  ++markCur;
  for (int v : vRoots)
    if (mark[v] != markCur) { mark[v] = markCur; nodes.push_back(v); }
  for (size_t q = 0; q < nodes.size(); q++) {
    int x = nodes[q];
    for (int j = 0; j < 2; j++) {
      int f = j ? fan1[x] : fan0[x];
      if (mark[f] == markCur || Kl_CutHas(U, f) || !isAnd[f]) continue;
      mark[f] = markCur;
      nodes.push_back(f);
    }
  }
}

// adds atom idx to the selection if it is compatible with it
bool KlMan::SelectAtom(int idx, KlCut& newU, std::vector<int>& added) {
  const KlAtom& a = atoms[idx];
  if (!Kl_CutUnion(selU, a.U, K, newU)) return false;
  Closure(a.O, a.U, added);
  for (int x : added)
    if (inSel[x] || Kl_CutHas(selU, x)) return false;
  for (int i = 0; i < a.U.n; i++)
    if (inSel[a.U.v[i]]) return false;
  if (!sel.empty() && !IsIrredundant(newU)) return false;
  return true;
}

// Chooses compatible atoms in ascending index order (non-increasing size).
// fPrint = 0: only updates the maximum size (best).
// fPrint = 1: prints every selection whose size equals best.
void KlMan::CombineRec(int last, int size, int nOut, int fPrint) {
  int nSlots = L - nOut;
  if (nSlots == 0) return;
  KlCut oldU = selU, newU;
  std::vector<int> added;
  // pass p < |U|: atoms sharing leaf p; last pass: atoms sharing no leaf
  for (int p = 0; p <= oldU.n; p++) {
    const std::vector<int>& list =
        p < oldU.n ? byLeaf[oldU.v[p]] : byMaxCount[K - oldU.n];
    size_t s = std::upper_bound(list.begin(), list.end(), last) - list.begin();
    for (; s < list.size(); s++) {
      int idx = list[s];
      const KlAtom& a = atoms[idx];
      // the remaining roots can add at most one atom of this size each
      int bound = size + a.size * (1 + nSlots - (int)a.O.size());
      if (fPrint ? bound < best : bound <= best) {
        if ((int)a.O.size() == 1) break;
        continue;
      }
      if ((int)a.O.size() > nSlots) continue;
      // every atom is taken from one list only
      int first = -1;
      for (int i = 0; i < oldU.n && first < 0; i++)
        if (Kl_CutHas(a.U, oldU.v[i])) first = i;
      if (p < oldU.n ? first != p : first >= 0) continue;
      if (!SelectAtom(idx, newU, added)) continue;
      int newSize = size + a.size;
      for (int x : added) inSel[x] = 1;
      sel.push_back(idx);
      selU = newU;
      if (!fPrint) {
        if (newSize > best) best = newSize;
      } else if (newSize == best) {
        KlRegion r;
        r.U = selU;
        for (int t : sel) {
          std::vector<int> nodes;
          Closure(atoms[t].O, atoms[t].U, nodes);
          r.O.insert(r.O.end(), atoms[t].O.begin(), atoms[t].O.end());
          r.S.insert(r.S.end(), nodes.begin(), nodes.end());
        }
        std::sort(r.O.begin(), r.O.end());
        std::sort(r.S.begin(), r.S.end());
        PrintRegion(r);
      }
      CombineRec(idx, newSize, nOut + a.O.size(), fPrint);
      selU = oldU;
      sel.pop_back();
      for (int x : added) inSel[x] = 0;
    }
  }
}

void KlMan::Combine() {
  if (atoms.empty()) return;
  // larger atoms first
  std::stable_sort(atoms.begin(), atoms.end(),
                   [](const KlAtom& a, const KlAtom& b) {
                     return a.size > b.size;
                   });
  byLeaf.assign(nObjs, std::vector<int>());
  byMaxCount.assign(K + 1, std::vector<int>());
  for (size_t i = 0; i < atoms.size(); i++) {
    for (int j = atoms[i].U.n; j <= K; j++) byMaxCount[j].push_back(i);
    for (int j = 0; j < atoms[i].U.n; j++)
      byLeaf[atoms[i].U.v[j]].push_back(i);
  }
  selU.n = 0;
  selU.sig = 0;
  best = atoms[0].size;
  CombineRec(-1, 0, 0, 0);  // maximum size
  CombineRec(-1, 0, 0, 1);  // all maximum KL cuts
}

// Flexibility of (U, V) by SAT on the miter of the handout (Fig. 2).  Only
// the logic that matters is encoded: the part of the fanout cone of V that
// reaches a PO is duplicated with the roots replaced by free variables p,
// and the two copies share everything else.  Each duplicated node x gets a
// difference variable e_x = x (+) x', with e_x -> e_fanin0 | e_fanin1, so
// that "no difference at the fanins" propagates without search.
void KlMan::PrintFlex(const KlCut& U, const std::vector<int>& V) {
  int n = U.n, m = V.size();
  std::vector<uint64_t> masks(1 << n, 0);
  uint64_t full = (m == 6) ? ~0ULL : ((1ULL << (1 << m)) - 1);

  // transitive fanout of the roots (roots excluded), fanins first
  std::vector<int> tfo;
  ++markCur;
  for (int v : V) mark[v] = markCur;
  std::vector<int> queue(V.begin(), V.end());
  for (size_t q = 0; q < queue.size(); q++)
    for (int f : fo[queue[q]])
      if (mark[f] != markCur) {
        mark[f] = markCur;
        queue.push_back(f);
        tfo.push_back(f);
      }
  std::sort(tfo.begin(), tfo.end(),
            [&](int a, int b) { return rank[a] < rank[b]; });
  // keep the part that reaches a PO: flag = 1
  for (int v : V) flag[v] = 0;  // the fanouts of a root read p
  for (int i = (int)tfo.size() - 1; i >= 0; i--) {
    int x = tfo[i];
    flag[x] = drvPo[x];
    for (size_t t = 0; t < fo[x].size() && !flag[x]; t++)
      flag[x] = flag[fo[x][t]];  // fanouts are later in tfo: already set
  }
  size_t nKeep = 0;
  for (size_t i = 0; i < tfo.size(); i++)
    if (flag[tfo[i]]) tfo[nKeep++] = tfo[i];
  for (size_t i = nKeep; i < tfo.size(); i++) flag[tfo[i]] = 0;
  tfo.resize(nKeep);
  // PO drivers that can change
  std::vector<int> drivers;
  for (int v : V) {
    if (drvPo[v]) drivers.push_back(v);
    flag[v] = 0;
  }
  for (int x : tfo) {
    if (drvPo[x]) drivers.push_back(x);
    flag[x] = 0;
  }

  // Random simulation first: a pattern x with U(x) = u on which forcing the
  // roots to c changes a PO shows that c is not in A(u).  SAT is then only
  // needed for the remaining (u, c) pairs.
  std::vector<char> fSeen(1 << n, 0);
  std::vector<int> orig(1 << n, 0);       // original root values under u
  std::vector<uint64_t> bad(1 << n, 0);   // root values known to be excluded
  std::vector<uint64_t> val;
  std::vector<int> uOf;
  // W words of patterns; the values of node id in the original network are
  // base[index(id) * W ...], where index is the identity if pIndex is NULL
  auto simulate = [&](const uint64_t* base, const std::vector<int>* pIndex,
                      int W) {
    auto at = [&](int id) {
      return base + (size_t)(pIndex ? (*pIndex)[id] : id) * W;
    };
    uOf.assign(64 * W, 0);
    for (int p = 0; p < 64 * W; p++) {
      int u = 0, c = 0;
      for (int i = 0; i < n; i++)
        u = 2 * u + (int)((at(U.v[i])[p / 64] >> (p % 64)) & 1);
      for (int j = 0; j < m; j++)
        c = 2 * c + (int)((at(V[j])[p / 64] >> (p % 64)) & 1);
      uOf[p] = u;
      fSeen[u] = 1;
      orig[u] = c;
    }
    if (drivers.empty()) return;
    for (int j = 0; j < m; j++) slot[V[j]] = j;
    for (size_t i = 0; i < tfo.size(); i++) slot[tfo[i]] = m + i;
    val.resize((m + tfo.size()) * W);
    for (int c = 0; c < (1 << m); c++) {
      for (int j = 0; j < m; j++)
        for (int w = 0; w < W; w++)
          val[j * W + w] = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
      for (size_t i = 0; i < tfo.size(); i++) {
        int x = tfo[i];
        const uint64_t* p0 = slot[fan0[x]] >= 0
                                 ? &val[(size_t)slot[fan0[x]] * W]
                                 : at(fan0[x]);
        const uint64_t* p1 = slot[fan1[x]] >= 0
                                 ? &val[(size_t)slot[fan1[x]] * W]
                                 : at(fan1[x]);
        uint64_t m0 = cmp0[x] ? ~0ULL : 0ULL, m1 = cmp1[x] ? ~0ULL : 0ULL;
        uint64_t* pOut = &val[(m + i) * W];
        for (int w = 0; w < W; w++) pOut[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
      }
      for (int w = 0; w < W; w++) {
        uint64_t diff = 0;
        for (int d : drivers)
          diff |= at(d)[w] ^ val[(size_t)slot[d] * W + w];
        for (int b = 0; diff; b++, diff >>= 1)
          if (diff & 1) bad[uOf[64 * w + b]] |= 1ULL << c;
      }
    }
    for (int v : V) slot[v] = -1;
    for (int x : tfo) slot[x] = -1;
  };
  simulate(&sim[0], NULL, KL_SIM_WORDS);

  // SAT solver with the miter.  T: duplicated nodes (fanins first); a
  // difference is looked for at the nodes with flag = 1.  nDepth < 0: the
  // complete fanin cones are encoded.  nDepth >= 0: only a window of that
  // depth around T, S and U is encoded and all other nodes are free
  // variables, so an UNSAT answer still holds for the whole network.
  sat_solver* pSat = NULL;
  std::vector<int> need, dup;
  std::vector<lit> lits;
  int varMu = -1;
  auto buildSolver = [&](const std::vector<int>& T, int nDepth) {
    need.clear();
    dup = T;
    std::vector<int> fExpand;  // parallel to need: 1 = AND gate is encoded
    ++mark2Cur;
    if (nDepth < 0) {
      std::vector<int> stack;
      for (int x : T) stack.push_back(x);
      for (int i = 0; i < n; i++) stack.push_back(U.v[i]);
      for (int v : V) stack.push_back(v);
      while (!stack.empty()) {
        int x = stack.back();
        stack.pop_back();
        if (mark2[x] == mark2Cur) continue;
        mark2[x] = mark2Cur;
        need.push_back(x);
        if (isAnd[x]) { stack.push_back(fan0[x]); stack.push_back(fan1[x]); }
      }
      // fanins first (needed by simulateLocal)
      std::sort(need.begin(), need.end(), [&](int a, int b) {
        return rank[a] != rank[b] ? rank[a] < rank[b] : a < b;
      });
      fExpand.assign(need.size(), 1);
    } else {
      // breadth-first from T, S and U
      std::vector<int> depth, inside;
      Closure(V, U, inside);
      auto add = [&](int x, int d) {
        if (mark2[x] == mark2Cur) return;
        mark2[x] = mark2Cur;
        need.push_back(x);
        depth.push_back(d);
      };
      for (int x : T) add(x, 0);
      for (int x : inside) add(x, 0);
      for (int i = 0; i < n; i++) add(U.v[i], 0);
      for (size_t q = 0; q < need.size(); q++) {
        int x = need[q];
        fExpand.push_back(isAnd[x] && depth[q] < nDepth);
        if (!fExpand[q]) continue;
        add(fan0[x], depth[q] + 1);
        add(fan1[x], depth[q] + 1);
      }
    }
    int nVars = 0;
    for (int x : need) varC[x] = nVars++;
    // forced copy (roots read p), difference and path variables
    std::vector<int> rootS(m);
    for (int j = 0; j < m; j++) {
      varD[V[j]] = nVars++;
      varE[V[j]] = nVars++;
      rootS[j] = nVars++;
    }
    for (int x : T) {
      varD[x] = nVars++;
      varE[x] = nVars++;
      varS[x] = nVars++;
    }
    varMu = nVars++;
    pSat = sat_solver_new();
    sat_solver_setnvars(pSat, nVars);
    for (size_t i = 0; i < need.size(); i++)
      if (fExpand[i] && isAnd[need[i]]) {
        int x = need[i];
        sat_solver_add_and(pSat, varC[x], varC[fan0[x]], varC[fan1[x]],
                           cmp0[x], cmp1[x], 0);
      }
    // s_x: x is on a path of differing nodes from a root to an observed
    // node.  s_x -> e_x, and s_x -> s_f for some fanout f unless x is
    // observed itself.
    auto addPath = [&](int x, int s) {
      lits.clear();
      lits.push_back(toLitCond(s, 1));
      lits.push_back(toLitCond(varE[x], 0));
      sat_solver_addclause(pSat, &lits[0], &lits[0] + lits.size());
      if (flag[x]) return;
      lits.clear();
      lits.push_back(toLitCond(s, 1));
      for (int f : fo[x])
        if (varS[f] >= 0) lits.push_back(toLitCond(varS[f], 0));
      sat_solver_addclause(pSat, &lits[0], &lits[0] + lits.size());
    };
    for (int j = 0; j < m; j++) {
      sat_solver_add_xor(pSat, varE[V[j]], varC[V[j]], varD[V[j]], 0);
      addPath(V[j], rootS[j]);
    }
    for (int x : T) {
      int f0 = fan0[x], f1 = fan1[x];
      sat_solver_add_and(pSat, varD[x], varD[f0] >= 0 ? varD[f0] : varC[f0],
                         varD[f1] >= 0 ? varD[f1] : varC[f1], cmp0[x], cmp1[x],
                         0);
      sat_solver_add_xor(pSat, varE[x], varC[x], varD[x], 0);
      // e_x -> e_fanin0 | e_fanin1
      lits.clear();
      lits.push_back(toLitCond(varE[x], 1));
      if (varE[f0] >= 0) lits.push_back(toLitCond(varE[f0], 0));
      if (varE[f1] >= 0) lits.push_back(toLitCond(varE[f1], 0));
      sat_solver_addclause(pSat, &lits[0], &lits[0] + lits.size());
      addPath(x, varS[x]);
    }
    // mu -> an observed node differs, through a path that starts at a root
    lits.clear();
    lits.push_back(toLitCond(varMu, 1));
    for (int v : V)
      if (flag[v]) lits.push_back(toLitCond(varE[v], 0));
    for (int x : T)
      if (flag[x]) lits.push_back(toLitCond(varE[x], 0));
    sat_solver_addclause(pSat, &lits[0], &lits[0] + lits.size());
    lits.clear();
    lits.push_back(toLitCond(varMu, 1));
    for (int j = 0; j < m; j++) lits.push_back(toLitCond(rootS[j], 0));
    sat_solver_addclause(pSat, &lits[0], &lits[0] + lits.size());
  };
  auto deleteSolver = [&]() {
    sat_solver_delete(pSat);
    pSat = NULL;
    for (int x : need) varC[x] = -1;
    for (int x : dup) varD[x] = varE[x] = varS[x] = -1;
    for (int v : V) varD[v] = varE[v] = -1;
  };

  // Simulation restricted to the logic in the solver.  fModel = 1: the last
  // satisfying assignment together with patterns that differ from it in a
  // few PIs (this usually settles many other (u, c) pairs); fModel = 0:
  // fresh random patterns.  need[] must be in topological order.
  std::vector<uint64_t> simM;
  auto simulateLocal = [&](int fModel) {
    const int W = KL_SIM_WORDS;
    simM.resize(need.size() * W);
    for (int x : need) {
      uint64_t* pOut = &simM[(size_t)varC[x] * W];
      if (isAnd[x]) {
        const uint64_t* p0 = &simM[(size_t)varC[fan0[x]] * W];
        const uint64_t* p1 = &simM[(size_t)varC[fan1[x]] * W];
        uint64_t m0 = cmp0[x] ? ~0ULL : 0ULL, m1 = cmp1[x] ? ~0ULL : 0ULL;
        for (int w = 0; w < W; w++) pOut[w] = (p0[w] ^ m0) & (p1[w] ^ m1);
      } else if (!fModel) {
        for (int w = 0; w < W; w++) pOut[w] = Rand64();
      } else {
        uint64_t b = sat_solver_var_value(pSat, varC[x]) ? ~0ULL : 0ULL;
        for (int w = 0; w < W; w++) {
          // each PI is flipped with probability 1/4 ... 1/32
          uint64_t flip = Rand64() & Rand64();
          for (int t = 0; t < w % 4; t++) flip &= Rand64();
          if (w == 0) flip &= ~1ULL;  // pattern 0 is the assignment itself
          pOut[w] = b ^ flip;
        }
      }
    }
    simulate(&simM[0], &varC, W);
  };

  // masks[u]: root values proved to be allowed; fDead[u]: u is never produced
  std::vector<char> fDead(1 << n, 0);
  auto undecided = [&](int u) {
    return full & ~bad[u] & ~masks[u] & ~(1ULL << orig[u]);
  };
  // Asks the SAT solver about everything undecided, with at most nConfLimit
  // conflicts per call (0 = no limit); returns 1 if a call hit the limit.
  // fWindow = 1: the solver holds a window, only UNSAT answers are used.
  auto satPass = [&](int nConfLimit, int fWindow) {
    int fLeft = 0;
    for (int u = 0; u < (1 << n); u++) {
      if (fDead[u]) continue;
      if (!fSeen[u]) {
        // is u produced by some PI assignment?
        lits.clear();
        for (int i = 0; i < n; i++)
          lits.push_back(toLitCond(varC[U.v[i]], !((u >> (n - 1 - i)) & 1)));
        int status = sat_solver_solve(pSat, &lits[0], &lits[0] + lits.size(),
                                      nConfLimit, 0, 0, 0);
        if (status == l_False) fDead[u] = 1;
        if (status == l_True && !fWindow) simulateLocal(1);  // sets fSeen[u]
        if (status != l_True || fWindow) {
          fLeft |= (status == l_Undef);
          continue;
        }
      }
      for (int c = 0; c < (1 << m); c++) {
        if (!((undecided(u) >> c) & 1)) continue;
        // is there a PI assignment that produces u and for which forcing
        // the roots to c changes a PO?
        lits.clear();
        for (int i = 0; i < n; i++)
          lits.push_back(toLitCond(varC[U.v[i]], !((u >> (n - 1 - i)) & 1)));
        for (int j = 0; j < m; j++)
          lits.push_back(toLitCond(varD[V[j]], !((c >> (m - 1 - j)) & 1)));
        lits.push_back(toLitCond(varMu, 0));
        int status = sat_solver_solve(pSat, &lits[0], &lits[0] + lits.size(),
                                      nConfLimit, 0, 0, 0);
        if (status == l_False) masks[u] |= 1ULL << c;
        if (status == l_True && !fWindow) {
          bad[u] |= 1ULL << c;
          simulateLocal(1);
        }
        fLeft |= (status == l_Undef);
      }
    }
    return fLeft;
  };
  // number of undecided questions
  auto countLeft = [&]() {
    int nLeft = 0;
    for (int u = 0; u < (1 << n); u++) {
      if (fDead[u]) continue;
      if (!fSeen[u]) { nLeft += 1 << m; continue; }
      for (uint64_t t = undecided(u); t; t &= t - 1) nLeft++;
    }
    return nLeft;
  };
  // Random simulation rounds while they keep excluding root values: stops
  // after nDry rounds in a row without progress (the remaining pairs are
  // then probably allowed and are left to SAT).
  int nRounds = 0;
  auto simRounds = [&](int nDry) {
    int nLeft = countLeft(), last = nRounds;
    while (nLeft && nRounds < KL_SIM_ROUNDS && nRounds - last < nDry) {
      simulateLocal(0);
      nRounds++;
      int nNew = countLeft();
      if (nNew < nLeft) last = nRounds;
      nLeft = nNew;
    }
  };
  for (int nWin = KL_WINDOW; nWin <= 4 * KL_WINDOW; nWin *= 4) {
    // 1. Windows: most allowed values and most leaf values that are never
    // produced have a local reason.  A difference must leave the window
    // through a node with a fanout outside (or a PO).
    if (drivers.empty() || !countLeft()) break;
    std::vector<int> win;
    for (int v : V) slot[v] = 0;
    for (int x : tfo) {
      int l0 = slot[fan0[x]], l1 = slot[fan1[x]];
      slot[x] = 1 + (l0 > l1 ? l0 : l1);
      if (slot[x] <= nWin) win.push_back(x);
    }
    for (int v : V) {
      flag[v] = drvPo[v];
      for (size_t i = 0; i < fo[v].size() && !flag[v]; i++)
        flag[v] = slot[fo[v][i]] > nWin;
    }
    for (int x : win) {
      flag[x] = drvPo[x];
      for (size_t i = 0; i < fo[x].size() && !flag[x]; i++)
        flag[x] = slot[fo[x][i]] > nWin;
    }
    for (int v : V) slot[v] = -1;
    for (int x : tfo) slot[x] = -1;
    buildSolver(win, nWin);
    satPass(KL_CONF_LIMIT, 1);
    deleteSolver();
    for (int v : V) flag[v] = 0;
    for (int x : win) flag[x] = 0;
  }
  if (!drivers.empty() && countLeft()) {
    // 2. Whole network: simulation, quick SAT calls, more simulation for
    // the hard queries, and finally SAT without a limit.
    for (int v : V) flag[v] = drvPo[v];
    for (int x : tfo) flag[x] = drvPo[x];
    buildSolver(tfo, -1);
    for (int v : V) flag[v] = 0;
    for (int x : tfo) flag[x] = 0;
    simRounds(32);
    if (satPass(KL_CONF_LIMIT, 0)) {
      simRounds(256);
      satPass(0, 0);
    }
    deleteSolver();
  }
  for (int u = 0; u < (1 << n); u++) {
    if (drivers.empty() || fDead[u]) masks[u] = full;  // no PO depends on V
    else masks[u] |= 1ULL << orig[u];  // the original root values
  }

  for (int j = 0; j < m; j++) printf("%s%d", j ? " " : "", V[j]);
  printf(":");
  for (int i = 0; i < n; i++) printf(" %d", U.v[i]);
  printf(":");
  for (int u = 0; u < (1 << n); u++)
    printf(" %llX", (unsigned long long)masks[u]);
  printf("\n");
}

// every root set: the outputs of S plus up to l - |O| more nodes of S
void KlMan::PrintRec(const KlRegion& r, const std::vector<int>& opt, int idx,
                     std::vector<int>& V) {
  std::vector<int> sorted(V);
  std::sort(sorted.begin(), sorted.end());
  PrintFlex(r.U, sorted);
  if ((int)V.size() == L) return;
  for (size_t i = idx; i < opt.size(); i++) {
    V.push_back(opt[i]);
    PrintRec(r, opt, i + 1, V);
    V.pop_back();
  }
}

void KlMan::PrintRegion(const KlRegion& r) {
  std::vector<int> opt;
  for (int s : r.S)
    if (!std::binary_search(r.O.begin(), r.O.end(), s)) opt.push_back(s);
  std::vector<int> V(r.O);
  PrintRec(r, opt, 0, V);
}

void KlMan::Run() {
  ReadNtk();
  EnumCuts();
  EnumAtoms();
  Simulate();
  Combine();
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int k = 0, l = 0;
  if (argc == 3) {
    k = atoi(argv[1]);
    l = atoi(argv[2]);
  }
  if (k < 1 || k > KL_MAXK || l < 1 || l > 6) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    Abc_Print(-2, "\t<k> : the maximum number of leaves (1 to %d)\n", KL_MAXK);
    Abc_Print(-2, "\t<l> : the maximum number of roots (1 to 6)\n");
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "This command works only on AIGs (run \"strash\" first).\n");
    return 1;
  }
  KlMan man(pNtk, k, l);
  man.Run();
  return 0;
}
