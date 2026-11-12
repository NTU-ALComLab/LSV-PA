#include "lsvCut.h"

#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <cassert>
#include <iterator>
#include <set>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

struct KlCut {
  std::vector<int> V, U;  // Sorted node IDs of the roots and the leaves.
  bool operator<(const KlCut& o) const {
    return V != o.V ? V < o.V : U < o.U;
  }
};

bool Has(const std::vector<int>& s, int id) {
  return std::binary_search(s.begin(), s.end(), id);
}

void PrintIds(const std::vector<int>& ids) {
  for (size_t i = 0; i < ids.size(); ++i)
    printf(i ? " %d" : "%d", ids[i]);
}

// (K3) Whether leaf pU has a path to a PI on which no other leaf lies.
bool ReachesPiAvoiding(Abc_Obj_t* pU, const std::vector<int>& U) {
  if (Abc_ObjIsCi(pU)) return true;
  std::set<int> visited;
  std::vector<Abc_Obj_t*> stack = {Abc_ObjFanin0(pU), Abc_ObjFanin1(pU)};
  while (!stack.empty()) {
    Abc_Obj_t* p = stack.back();
    stack.pop_back();
    int id = Abc_ObjId(p);
    if (Has(U, id) || !visited.insert(id).second) continue;
    if (Abc_ObjIsCi(p)) return true;
    if (Abc_AigNodeIsConst(p)) continue;
    stack.push_back(Abc_ObjFanin0(p));
    stack.push_back(Abc_ObjFanin1(p));
  }
  return false;
}

// Returns the size of the KL cut (U, V), or -1 if it violates (K1)-(K4).
// The size limits of (K1) are guaranteed by the enumeration.
int KlCutSize(Abc_Ntk_t* pNtk, const std::vector<int>& V,
              const std::vector<int>& U) {
  // (K1) U and V are disjoint.
  for (int v : V)
    if (Has(U, v)) return -1;

  // (K2) Traverse from the roots towards the PIs, stopping at the leaves.
  // Roots inside the cone of another root are passed through.
  std::set<int> visited, interior, reached;
  std::vector<Abc_Obj_t*> stack;
  for (int v : V) stack.push_back(Abc_NtkObj(pNtk, v));
  while (!stack.empty()) {
    Abc_Obj_t* p = stack.back();
    stack.pop_back();
    int id = Abc_ObjId(p);
    if (!visited.insert(id).second) continue;
    if (Has(U, id)) {
      reached.insert(id);
      continue;
    }
    if (Abc_ObjIsCi(p)) return -1;  // A path reaches a PI avoiding U.
    if (Abc_AigNodeIsConst(p)) continue;
    if (!Has(V, id)) interior.insert(id);
    stack.push_back(Abc_ObjFanin0(p));
    stack.push_back(Abc_ObjFanin1(p));
  }

  // (K3) Every leaf is reached from a root and continues to a PI alone.
  if (reached.size() != U.size()) return -1;
  for (int u : U)
    if (!ReachesPiAvoiding(Abc_NtkObj(pNtk, u), U)) return -1;

  // (K4) Interior nodes only feed interior nodes or roots, never a PO.
  for (int w : interior) {
    Abc_Obj_t *p = Abc_NtkObj(pNtk, w), *pFanout;
    int j;
    Abc_ObjForEachFanout(p, pFanout, j) {
      if (Abc_ObjIsCo(pFanout)) return -1;
      int fid = Abc_ObjId(pFanout);
      if (!interior.count(fid) && !Has(V, fid)) return -1;
    }
  }
  return (int)V.size() + (int)interior.size();
}

class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* pNtk, int k, int l) : pNtk_(pNtk), k_(k), l_(l) {
    std::vector<Lsv_Cuts> cuts(Abc_NtkObjNumMax(pNtk));
    std::vector<bool> done(cuts.size(), false);
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachNode(pNtk, pObj, i) {  // AND nodes in ascending ID order.
      int id = Abc_ObjId(pObj);
      Lsv_Cuts mine;
      for (const Lsv_Cut& c : Lsv_EnumerateCuts(pObj, k, cuts, done))
        if (!(c.size() == 1 && c[0] == id)) mine.push_back(c);  // Not {v}.
      nodeIds_.push_back(id);
      nodeCuts_.push_back(mine);
    }
  }

  const std::vector<KlCut>& Run() {
    std::vector<int> V, U;
    Combine(0, V, U);
    return maxCuts_;
  }

 private:
  // Every root v of a KL cut reaches a k-feasible cut of v, and the leaves
  // are the union of these cuts, so picking one cut per root covers all KL
  // cuts. Different picks may give the same (U, V), hence the dedup set.
  void Combine(int start, std::vector<int>& V, const std::vector<int>& U) {
    for (int i = start; i < (int)nodeIds_.size(); ++i) {
      for (const Lsv_Cut& c : nodeCuts_[i]) {
        std::vector<int> merged;
        std::set_union(U.begin(), U.end(), c.begin(), c.end(),
                       std::back_inserter(merged));
        if ((int)merged.size() > k_) continue;
        V.push_back(nodeIds_[i]);
        Consider(V, merged);
        if ((int)V.size() < l_) Combine(i + 1, V, merged);
        V.pop_back();
      }
    }
  }

  void Consider(const std::vector<int>& V, const std::vector<int>& U) {
    KlCut cut{V, U};
    if (!tried_.insert(cut).second) return;
    int size = KlCutSize(pNtk_, V, U);
    if (size < 0) return;
    if (size > best_) {
      best_ = size;
      maxCuts_.clear();
    }
    if (size == best_) maxCuts_.push_back(cut);
  }

  Abc_Ntk_t* pNtk_;
  int k_, l_, best_ = -1;
  std::vector<int> nodeIds_;
  std::vector<Lsv_Cuts> nodeCuts_;
  std::set<KlCut> tried_;
  std::vector<KlCut> maxCuts_;
};

// Miter of Fig. 2. PIs: X (original order), then p_1..p_m (order of V).
// POs: mu, then the leaves u_1..u_n taken from copy C.
Abc_Ntk_t* BuildMiter(Abc_Ntk_t* pNtk, const KlCut& cut) {
  Abc_Ntk_t* pMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t* pMan = (Abc_Aig_t*)pMiter->pManFunc;
  std::vector<Abc_Obj_t*> c0(Abc_NtkObjNumMax(pNtk), nullptr);
  std::vector<Abc_Obj_t*> c1(c0.size(), nullptr);
  Abc_Obj_t* pObj;
  int i;

  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  c0[constId] = c1[constId] = Abc_AigConst1(pMiter);
  Abc_NtkForEachCi(pNtk, pObj, i)
    c0[Abc_ObjId(pObj)] = c1[Abc_ObjId(pObj)] = Abc_NtkCreatePi(pMiter);
  for (int v : cut.V) c1[v] = Abc_NtkCreatePi(pMiter);

  // Structural hashing shares the logic of C and C' outside the TFO of V.
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 1);  // Include dangling nodes.
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    int id = Abc_ObjId(pObj);
    int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
    int n0 = Abc_ObjFaninC0(pObj), n1 = Abc_ObjFaninC1(pObj);
    c0[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(c0[f0], n0),
                        Abc_ObjNotCond(c0[f1], n1));
    if (!Has(cut.V, id))
      c1[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(c1[f0], n0),
                          Abc_ObjNotCond(c1[f1], n1));
  }
  Vec_PtrFree(vNodes);

  Abc_Obj_t* mu = Abc_ObjNot(Abc_AigConst1(pMiter));
  Abc_NtkForEachCo(pNtk, pObj, i) {
    int d = Abc_ObjFaninId0(pObj), fc = Abc_ObjFaninC0(pObj);
    mu = Abc_AigOr(pMan, mu,
                   Abc_AigXor(pMan, Abc_ObjNotCond(c0[d], fc),
                              Abc_ObjNotCond(c1[d], fc)));
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), mu);
  for (int u : cut.U) Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), c0[u]);

  Abc_NtkAddDummyPiNames(pMiter);
  Abc_NtkAddDummyPoNames(pMiter);
  return pMiter;
}

int Solve(sat_solver* pSat, std::vector<int>& lits) {
  return sat_solver_solve(pSat, lits.data(), lits.data() + lits.size(), 0, 0,
                          0, 0);
}

void PrintKlFlex(Abc_Ntk_t* pNtk, const KlCut& cut) {
  const int n = cut.U.size(), m = cut.V.size();
  const int nCis = Abc_NtkCiNum(pNtk);
  Abc_Ntk_t* pMiter = BuildMiter(pNtk, cut);
  Aig_Man_t* pAig = Abc_NtkToDar(pMiter, 0, 0);
  // No PO is asserted; mu and U are constrained by assumptions only.
  Cnf_Dat_t* pCnf = Cnf_Derive(pAig, Aig_ManCoNum(pAig));
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
  assert(pSat != nullptr);

  int varMu = pCnf->pVarNums[Aig_ManCo(pAig, 0)->Id];
  std::vector<int> varU(n), varP(m);
  for (int i = 0; i < n; ++i)
    varU[i] = pCnf->pVarNums[Aig_ManCo(pAig, 1 + i)->Id];
  for (int j = 0; j < m; ++j)
    varP[j] = pCnf->pVarNums[Aig_ManCi(pAig, nCis + j)->Id];

  PrintIds(cut.V);
  printf(": ");
  PrintIds(cut.U);
  printf(":");
  for (int u = 0; u < (1 << n); ++u) {
    std::vector<int> lits;
    for (int i = 0; i < n; ++i)  // u_1 (smallest ID) is the MSB.
      lits.push_back(Abc_Var2Lit(varU[i], !((u >> (n - 1 - i)) & 1)));
    unsigned mask = 0;
    if (Solve(pSat, lits) == l_False) {
      mask = (1u << (1 << m)) - 1;  // u is never produced.
    } else {
      for (int c = 0; c < (1 << m); ++c) {
        std::vector<int> a = lits;
        for (int j = 0; j < m; ++j)
          a.push_back(Abc_Var2Lit(varP[j], !((c >> (m - 1 - j)) & 1)));
        a.push_back(Abc_Var2Lit(varMu, 0));
        // UNSAT: no PI assignment producing u notices roots forced to c.
        if (Solve(pSat, a) == l_False) mask |= 1u << c;
      }
    }
    printf(" %X", mask);
  }
  printf("\n");

  sat_solver_delete(pSat);
  Cnf_DataFree(pCnf);
  Aig_ManStop(pAig);
  Abc_NtkDelete(pMiter);
}

}  // namespace

int Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  // Enumerate first: building the miters overwrites traversal IDs.
  std::vector<KlCut> maxCuts = KlEnumerator(pNtk, k, l).Run();
  for (const KlCut& cut : maxCuts) PrintKlFlex(pNtk, cut);
  return 0;
}
