#include "lsvCuts.h"

#include "base/abc/abc.h"
#include "base/main/main.h"

// SAT / CNF interfaces
#include "aig/aig/aig.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>

// Hidden debug flag: `lsv_kl_flex <k> <l> [-v]` prints all KL cuts (not
// just the maximum ones) with their flexibility values for self-checks.
static int gDebug = 0;

static int Lsv_KlFlexParseArgs(int argc, char** argv, int& k, int& l) {
  if (argc < 3 || argc > 4 || argv[1] == nullptr || argv[1][0] == '-' ||
      argv[2] == nullptr || argv[2][0] == '-') {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l> [-v]\n");
    Abc_Print(-2, "\tEnumerate maximum KL cuts and print their flexibility.\n");
    return 0;
  }

  char* end = nullptr;
  long kLong = std::strtol(argv[1], &end, 10);
  if (end == argv[1] || *end != '\0' || kLong < 1 || kLong > 16) {
    Abc_Print(-1, "Error: k must be an integer in the range 1..16.\n");
    return 0;
  }
  long lLong = std::strtol(argv[2], &end, 10);
  if (end == argv[2] || *end != '\0' || lLong < 1 || lLong > 8) {
    Abc_Print(-1, "Error: l must be an integer in the range 1..8.\n");
    return 0;
  }
  k = static_cast<int>(kLong);
  l = static_cast<int>(lLong);

  if (argc == 4) {
    if (std::strcmp(argv[3], "-v") == 0 || std::strcmp(argv[3], "--verbose") == 0) {
      gDebug = 1;
    } else {
      Abc_Print(-1, "Error: unknown flag '%s'.\n", argv[3]);
      return 0;
    }
  }
  return 1;
}

// ---------------------------------------------------------------------------
// State for enumeration and KL-cut record.
// ---------------------------------------------------------------------------

namespace {

struct State {
  std::vector<int> V;
  std::vector<int> U;
  bool operator<(const State& o) const {
    if (V != o.V) return V < o.V;
    return U < o.U;
  }
};

struct KlCut {
  std::vector<int> V;
  std::vector<int> U;
  std::vector<int> Interior;
  int size;
};

class KlMarks {
 public:
  std::vector<int> stamp;
  int counter;
  explicit KlMarks(int n) : stamp(n, 0), counter(0) {}
  void NewStamp() { ++counter; }
  bool IsMarked(int id) const { return stamp[id] == counter; }
  void Mark(int id) { stamp[id] = counter; }
};

std::vector<int> Lsv_SortedUnion(const std::vector<int>& a,
                                  const std::vector<int>& b) {
  std::vector<int> result;
  result.reserve(a.size() + b.size());
  std::set_union(a.begin(), a.end(), b.begin(), b.end(),
                 std::back_inserter(result));
  return result;
}

// DFS downward from pNode; nodes in `inU` are barriers (do not enter but
// record each one we hit on the frontier). PIs and const1 are terminal.
// `visited` collects every node we *entered* (NOT including barrier hits).
void Lsv_KlVisitDown(Abc_Obj_t* pNode, KlMarks& mk,
                     const std::vector<char>& inU,
                     std::vector<int>& frontier,
                     std::vector<int>& visited) {
  int id = Abc_ObjId(pNode);
  if (mk.IsMarked(id)) return;
  mk.Mark(id);
  visited.push_back(id);

  if (Abc_AigNodeIsConst(pNode) || Abc_ObjIsPi(pNode)) return;
  if (!Abc_ObjIsNode(pNode)) return;

  Abc_Obj_t* c0 = Abc_ObjRegular(Abc_ObjChild0(pNode));
  Abc_Obj_t* c1 = Abc_ObjRegular(Abc_ObjChild1(pNode));
  if (inU[Abc_ObjId(c0)]) {
    frontier.push_back(Abc_ObjId(c0));
  } else {
    Lsv_KlVisitDown(c0, mk, inU, frontier, visited);
  }
  if (inU[Abc_ObjId(c1)]) {
    frontier.push_back(Abc_ObjId(c1));
  } else {
    Lsv_KlVisitDown(c1, mk, inU, frontier, visited);
  }
}

bool Lsv_KlValidateAndSize(Abc_Ntk_t* pNtk, const std::vector<int>& V,
                           const std::vector<int>& U, int& size,
                           std::vector<int>& interior) {
  int maxId = Abc_NtkObjNumMax(pNtk);

  std::vector<char> inU(maxId, 0);
  for (int u : U) inU[u] = 1;
  std::vector<char> isRoot(maxId, 0);
  for (int v : V) isRoot[v] = 1;

  // Downward traversal from V with barriers = U.
  KlMarks mk(maxId);
  mk.NewStamp();
  std::vector<int> visited;
  std::vector<int> frontier;
  for (int vId : V) {
    Lsv_KlVisitDown(Abc_NtkObj(pNtk, vId), mk, inU, frontier, visited);
  }

  // Defensive K2: any PI reached and not in U violates cut-blocking.
  for (int id : visited) {
    Abc_Obj_t* obj = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsPi(obj) && !inU[id]) return false;
  }

  std::sort(frontier.begin(), frontier.end());
  frontier.erase(std::unique(frontier.begin(), frontier.end()), frontier.end());

  interior.clear();
  for (int id : visited) {
    if (isRoot[id]) continue;
    Abc_Obj_t* obj = Abc_NtkObj(pNtk, id);
    if (Abc_AigNodeIsConst(obj) || Abc_ObjIsPi(obj)) continue;
    if (!Abc_ObjIsNode(obj)) continue;
    interior.push_back(id);
  }
  std::sort(interior.begin(), interior.end());

  // K3: every u ∈ U must be on a root->PI path with u as the only leaf.
  // (u in frontier) AND (u can reach a PI avoiding U \ {u}).
  std::vector<char> inUExcept(maxId, 0);
  for (int u : U) inUExcept[u] = 1;
  for (int u : U) {
    bool inFrontier = false;
    for (int f : frontier) {
      if (f == u) { inFrontier = true; break; }
    }
    if (!inFrontier) return false;

    inUExcept[u] = 0;
    KlMarks mk2(maxId);
    mk2.NewStamp();
    std::vector<int> vis2;
    Lsv_KlVisitDown(Abc_NtkObj(pNtk, u), mk2, inUExcept,
                    /*frontier*/ vis2, vis2);
    bool reachedPI = false;
    for (int id : vis2) {
      if (Abc_ObjIsPi(Abc_NtkObj(pNtk, id))) { reachedPI = true; break; }
    }
    inUExcept[u] = 1;
    if (!reachedPI) return false;
  }

  // K4: fanouts of interior nodes are interior or roots; no PO fanout.
  std::vector<char> inInterior(maxId, 0);
  for (int id : interior) inInterior[id] = 1;
  for (int wId : interior) {
    Abc_Obj_t* w = Abc_NtkObj(pNtk, wId);
    Abc_Obj_t* f;
    int j;
    Abc_ObjForEachFanout(w, f, j) {
      if (Abc_ObjIsPo(f)) return false;
      int fId = Abc_ObjId(f);
      if (!inInterior[fId] && !isRoot[fId]) return false;
    }
  }

  size = static_cast<int>(V.size()) + static_cast<int>(interior.size());
  return true;
}

void Lsv_KlSearch(Abc_Ntk_t* pNtk, const Lsv_AllCuts& allCuts,
                  std::vector<KlCut>& candidates, std::set<State>& seen,
                  State state, int k, int l) {
  int size = 0;
  std::vector<int> interior;
  bool valid = Lsv_KlValidateAndSize(pNtk, state.V, state.U, size, interior);
  if (valid) {
    KlCut cut;
    cut.V = state.V;
    cut.U = state.U;
    cut.Interior = interior;
    cut.size = size;
    candidates.push_back(cut);
  }
  if ((int)state.V.size() >= l) return;

  int maxId = Abc_NtkObjNumMax(pNtk);
  std::vector<char> inV(maxId, 0), inU(maxId, 0);
  for (int v : state.V) inV[v] = 1;
  for (int u : state.U) inU[u] = 1;

  Abc_Obj_t* pNode;
  int i;
  Abc_NtkForEachNode(pNtk, pNode, i) {
    int wId = Abc_ObjId(pNode);
    if (inV[wId] || inU[wId]) continue;
    const Lsv_CutList& wCuts = allCuts[wId];
    for (const Lsv_Cut& c : wCuts) {
      if (c.size() == 1 && c[0] == wId) continue;
      std::vector<int> newU = Lsv_SortedUnion(state.U, c);
      if ((int)newU.size() > k) continue;
      State ns;
      ns.V = state.V;
      ns.V.push_back(wId);
      std::sort(ns.V.begin(), ns.V.end());
      ns.U = newU;
      if (seen.count(ns)) continue;
      seen.insert(ns);
      Lsv_KlSearch(pNtk, allCuts, candidates, seen, ns, k, l);
    }
  }
}

// ---------------------------------------------------------------------------
// Miter construction: copy C (regular) + copy C' (roots forced to p_j) +
// leaf POs from copy C + single OR-of-XORs output mu. See the assignment's
// Fig. 2 for the structure; structural hashing auto-shares logic outside V.
// ---------------------------------------------------------------------------

struct MiterResult {
  Abc_Ntk_t* pNtkMiter;
  Aig_Man_t* pAig;
  Cnf_Dat_t* pCnf;
  sat_solver* pSat;
  std::vector<int> leafVars;   // CNF var per leaf (ascending U order)
  std::vector<int> pVars;      // CNF var per p_j (ascending V order)
  int muVar;                   // CNF var of mu
};

bool Lsv_KlBuildMiter(Abc_Ntk_t* pNtk, const KlCut& cut, MiterResult& r) {
  int nPI = Abc_NtkPiNum(pNtk);
  int m = static_cast<int>(cut.V.size());
  int n = static_cast<int>(cut.U.size());

  r.pNtkMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = reinterpret_cast<Abc_Aig_t*>(r.pNtkMiter->pManFunc);

  // PIs in order: X_1..X_|X|, then p_{v_1}..p_{v_m} (one per root in V order).
  std::vector<Abc_Obj_t*> newX(nPI);
  Abc_Obj_t* pPi;
  int i;
  Abc_NtkForEachPi(pNtk, pPi, i) {
    newX[i] = Abc_NtkCreatePi(r.pNtkMiter);
  }
  std::map<int, Abc_Obj_t*> rootToNewPi;
  for (int vId : cut.V) {
    rootToNewPi[vId] = Abc_NtkCreatePi(r.pNtkMiter);
  }

  // Literal maps.
  int maxId = Abc_NtkObjNumMax(pNtk);
  std::vector<Abc_Obj_t*> litC(maxId, nullptr);
  std::vector<Abc_Obj_t*> litCp(maxId, nullptr);

  // const1: id 0 in strashed networks.
  Abc_Obj_t* pConst1 = Abc_AigConst1(r.pNtkMiter);
  litC[0] = pConst1;
  litCp[0] = pConst1;

  // PIs: same new PI for both copies.
  i = 0;
  Abc_NtkForEachPi(pNtk, pPi, i) {
    int id = Abc_ObjId(pPi);
    litC[id] = newX[i];
    litCp[id] = newX[i];
  }

  // Internal AND nodes: ascending ID order is topological for strashed nets.
  Abc_Obj_t* pNode;
  Abc_NtkForEachNode(pNtk, pNode, i) {
    int wId = Abc_ObjId(pNode);
    Abc_Obj_t* c0 = Abc_ObjChild0(pNode);
    Abc_Obj_t* c1 = Abc_ObjChild1(pNode);
    Abc_Obj_t* r0 = Abc_ObjRegular(c0);
    Abc_Obj_t* r1 = Abc_ObjRegular(c1);
    int r0Id = Abc_ObjId(r0);
    int r1Id = Abc_ObjId(r1);

    Abc_Obj_t* lit0C = Abc_ObjNotCond(litC[r0Id], Abc_ObjIsComplement(c0));
    Abc_Obj_t* lit1C = Abc_ObjNotCond(litC[r1Id], Abc_ObjIsComplement(c1));
    litC[wId] = Abc_AigAnd(pMan, lit0C, lit1C);

    auto it = rootToNewPi.find(wId);
    if (it != rootToNewPi.end()) {
      litCp[wId] = it->second;
    } else {
      Abc_Obj_t* lit0Cp = Abc_ObjNotCond(litCp[r0Id], Abc_ObjIsComplement(c0));
      Abc_Obj_t* lit1Cp = Abc_ObjNotCond(litCp[r1Id], Abc_ObjIsComplement(c1));
      litCp[wId] = Abc_AigAnd(pMan, lit0Cp, lit1Cp);
    }
  }

  // mu = OR over PO pairs of XOR(z_C, z_C').
  Abc_Obj_t* mu = nullptr;
  Abc_NtkForEachPo(pNtk, pPi, i) {
    Abc_Obj_t* driver = Abc_ObjChild0(pPi);
    int fCompl = Abc_ObjIsComplement(driver);
    int drvId = Abc_ObjId(Abc_ObjRegular(driver));
    Abc_Obj_t* zC = Abc_ObjNotCond(litC[drvId], fCompl);
    Abc_Obj_t* zCp = Abc_ObjNotCond(litCp[drvId], fCompl);
    Abc_Obj_t* x = Abc_AigXor(pMan, zC, zCp);
    mu = (mu == nullptr) ? x : Abc_AigOr(pMan, mu, x);
  }

  // POs: mu first, then one PO per leaf reading copy C's value of u.
  Abc_Obj_t* pMuPo = Abc_NtkCreatePo(r.pNtkMiter);
  Abc_ObjAddFanin(pMuPo, mu);
  for (int u : cut.U) {
    Abc_Obj_t* pPo = Abc_NtkCreatePo(r.pNtkMiter);
    Abc_ObjAddFanin(pPo, litC[u]);
  }

  // To AIG -> CNF -> SAT solver (free PO variables: no assertions).
  r.pAig = Abc_NtkToDar(r.pNtkMiter, 0, 0);
  if (r.pAig == nullptr) return false;
  r.pCnf = Cnf_Derive(r.pAig, Aig_ManCoNum(r.pAig));
  if (r.pCnf == nullptr) {
    Aig_ManStop(r.pAig);
    r.pAig = nullptr;
    return false;
  }
  r.pSat = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(r.pCnf, 1, 0));
  if (r.pSat == nullptr) {
    Cnf_DataFree(r.pCnf);
    r.pCnf = nullptr;
    Aig_ManStop(r.pAig);
    r.pAig = nullptr;
    return false;
  }

  r.muVar = r.pCnf->pVarNums[Aig_ManCo(r.pAig, 0)->Id];
  r.leafVars.resize(n);
  for (int k = 0; k < n; ++k) {
    r.leafVars[k] = r.pCnf->pVarNums[Aig_ManCo(r.pAig, 1 + k)->Id];
  }
  r.pVars.resize(m);
  for (int j = 0; j < m; ++j) {
    r.pVars[j] = r.pCnf->pVarNums[Aig_ManCi(r.pAig, nPI + j)->Id];
  }
  return true;
}

void Lsv_KlFreeMiter(MiterResult& r) {
  if (r.pSat) { sat_solver_delete(r.pSat); r.pSat = nullptr; }
  if (r.pCnf) { Cnf_DataFree(r.pCnf); r.pCnf = nullptr; }
  if (r.pAig) { Aig_ManStop(r.pAig); r.pAig = nullptr; }
  if (r.pNtkMiter) { Abc_NtkDelete(r.pNtkMiter); r.pNtkMiter = nullptr; }
}

// Q1: is leaf-value u produced by some PI assignment? UNSAT -> A(u) = full.
// Q2: per c, with U=u, p=c, mu=1: SAT -> c excluded; UNSAT -> c included.
void Lsv_KlComputeFlex(const MiterResult& r, const KlCut& cut,
                      std::vector<uint64_t>& F) {
  int n = static_cast<int>(cut.U.size());
  int m = static_cast<int>(cut.V.size());
  int numU = 1 << n;
  int numC = 1 << m;
  F.assign(numU, (1ULL << numC) - 1);  // default: full mask (SDC)

  std::vector<int> assump(n + m + 1);

  for (int u = 0; u < numU; ++u) {
    int nA = 0;
    for (int k = 0; k < n; ++k) {
      int bit = (u >> (n - 1 - k)) & 1;  // leaf k = bit (n-1-k) of u
      assump[nA++] = Abc_Var2Lit(r.leafVars[k], bit ^ 1);
    }
    int st = sat_solver_solve(r.pSat, assump.data(), assump.data() + nA,
                              0, 0, 0, 0);
    if (st == l_Undef || st == l_False) continue;  // SDC (UNSAT) or unknown
    // SAT: u producible; query Q2 for each c.
    uint64_t mask = 0;
    for (int c = 0; c < numC; ++c) {
      int nA2 = 0;
      for (int k = 0; k < n; ++k) {
        int bit = (u >> (n - 1 - k)) & 1;
        assump[nA2++] = Abc_Var2Lit(r.leafVars[k], bit ^ 1);
      }
      for (int j = 0; j < m; ++j) {
        int bit = (c >> (m - 1 - j)) & 1;
        assump[nA2++] = Abc_Var2Lit(r.pVars[j], bit ^ 1);
      }
      assump[nA2++] = Abc_Var2Lit(r.muVar, 0);  // mu = 1
      int st2 = sat_solver_solve(r.pSat, assump.data(), assump.data() + nA2,
                                 0, 0, 0, 0);
      if (st2 == l_Undef || st2 == l_False) {
        mask |= (1ULL << c);  // UNSAT -> c ∈ A(u)
      }
      // SAT -> c ∉ A(u), no bit set
    }
    F[u] = mask;
  }
}

void Lsv_KlPrintCut(const KlCut& cut, const std::vector<uint64_t>& F) {
  for (size_t i = 0; i < cut.V.size(); ++i)
    std::printf("%s%d", i ? " " : "", cut.V[i]);
  std::printf(":");
  for (size_t i = 0; i < cut.U.size(); ++i)
    std::printf(" %d", cut.U[i]);
  std::printf(":");
  for (size_t i = 0; i < F.size(); ++i) {
    unsigned long long hex = static_cast<unsigned long long>(F[i]);
    if (hex == 0) std::printf(" 0");
    else std::printf(" %llX", hex);
  }
  std::printf("\n");
}

}  // namespace

int Lsv_KlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (pNtk == nullptr) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The current network is not an AIG. Run strash first.\n");
    return 1;
  }

  int k = 0, l = 0;
  if (!Lsv_KlFlexParseArgs(argc, argv, k, l)) {
    return 1;
  }

  const int maxObjectId = Abc_NtkObjNumMax(pNtk);

  // Step 1: per-node PA1 cuts.
  Lsv_AllCuts allCuts(maxObjectId);
  std::vector<char> computed(maxObjectId, 0);
  Abc_Obj_t* pNode;
  int i;
  Abc_NtkForEachNode(pNtk, pNode, i) {
    Lsv_ComputeCuts(pNode, k, allCuts, computed);
  }

  // Steps 2-3: enumerate + K-checks.
  std::vector<KlCut> candidates;
  std::set<State> seen;
  Abc_NtkForEachNode(pNtk, pNode, i) {
    int wId = Abc_ObjId(pNode);
    const Lsv_CutList& wCuts = allCuts[wId];
    for (const Lsv_Cut& c : wCuts) {
      if (c.size() == 1 && c[0] == wId) continue;
      State seed;
      seed.V.push_back(wId);
      seed.U = c;
      if (seen.count(seed)) continue;
      seen.insert(seed);
      Lsv_KlSearch(pNtk, allCuts, candidates, seen, seed, k, l);
    }
  }

  if (candidates.empty()) return 0;  // "no KL cut" -> print nothing

  // Determine maximum size; in -v mode print all candidates + flex.
  int maxSize = 0;
  for (const KlCut& c : candidates)
    if (c.size > maxSize) maxSize = c.size;

  if (gDebug) {
    std::printf("Found %zu valid KL cuts (k=%d l=%d), max size = %d.\n",
                candidates.size(), k, l, maxSize);
    for (const KlCut& c : candidates) {
      std::printf("-- computing flexibility for size=%d cut --\n", c.size);
      MiterResult mr;
      if (!Lsv_KlBuildMiter(pNtk, c, mr)) {
        std::printf("  miter build failed.\n");
        continue;
      }
      std::vector<uint64_t> F;
      Lsv_KlComputeFlex(mr, c, F);
      Lsv_KlPrintCut(c, F);
      Lsv_KlFreeMiter(mr);
    }
    return 0;
  }

  // Production: only the maximum KL cuts, in stable V-then-U order.
  std::vector<const KlCut*> maxCuts;
  for (const KlCut& c : candidates)
    if (c.size == maxSize) maxCuts.push_back(&c);
  std::sort(maxCuts.begin(), maxCuts.end(),
            [](const KlCut* a, const KlCut* b) {
              if (a->V != b->V) return a->V < b->V;
              return a->U < b->U;
            });

  for (const KlCut* cut : maxCuts) {
    MiterResult mr;
    if (!Lsv_KlBuildMiter(pNtk, *cut, mr)) continue;
    std::vector<uint64_t> F;
    Lsv_KlComputeFlex(mr, *cut, F);
    Lsv_KlPrintCut(*cut, F);
    Lsv_KlFreeMiter(mr);
  }
  return 0;
}
