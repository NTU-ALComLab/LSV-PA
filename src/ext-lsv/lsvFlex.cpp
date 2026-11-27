#include "ext-lsv/lsvFlex.h"

#include "ext-lsv/lsvCut.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

// Miter of Fig. 2 in the spec.
//   PIs: the PIs of N (shared by both copies), then p_1..p_m.
//   POs: mu, then the leaves u_1..u_n taken from copy C.
// Copy C is N itself; in copy C' every fanout of root v_j reads p_j.
// mu = OR over POs of (Z_i XOR Z'_i), so mu(x, p) = 1 iff Z_{V<-p}(x) != Z(x).
// Structural hashing shares all logic outside the fanout cone of V.
Abc_Ntk_t* BuildMiter(Abc_Ntk_t* pNtk, const Lsv_KlCut& cut) {
  Abc_Ntk_t* pMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  pMiter->pName = Extra_UtilStrsav("kl_miter");
  Abc_Aig_t* pMan = (Abc_Aig_t*)pMiter->pManFunc;

  const int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<Abc_Obj_t*> mapC(nObjs, nullptr);  // node of N -> copy C
  std::vector<Abc_Obj_t*> mapD(nObjs, nullptr);  // node of N -> copy C'
  const int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  mapC[constId] = mapD[constId] = Abc_AigConst1(pMiter);

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk, pObj, i) {
    Abc_Obj_t* pPi = Abc_NtkCreatePi(pMiter);
    mapC[Abc_ObjId(pObj)] = mapD[Abc_ObjId(pObj)] = pPi;
  }
  std::vector<int> rootIndex(nObjs, -1);
  std::vector<Abc_Obj_t*> rootVars;
  for (size_t j = 0; j < cut.roots.size(); j++) {
    rootIndex[cut.roots[j]] = (int)j;
    rootVars.push_back(Abc_NtkCreatePi(pMiter));
  }

  for (Abc_Obj_t* pObj : Lsv_TopoAnds(pNtk)) {
    const int id = Abc_ObjId(pObj);
    const int f0 = Abc_ObjFaninId0(pObj);
    const int f1 = Abc_ObjFaninId1(pObj);
    mapC[id] = Abc_AigAnd(pMan, Abc_ObjNotCond(mapC[f0], Abc_ObjFaninC0(pObj)),
                          Abc_ObjNotCond(mapC[f1], Abc_ObjFaninC1(pObj)));
    if (rootIndex[id] >= 0) {
      mapD[id] = rootVars[rootIndex[id]];
    } else {
      mapD[id] =
          Abc_AigAnd(pMan, Abc_ObjNotCond(mapD[f0], Abc_ObjFaninC0(pObj)),
                     Abc_ObjNotCond(mapD[f1], Abc_ObjFaninC1(pObj)));
    }
  }

  // A PO driven by a root reads mapD[root] = p_j, as forcing requires.
  Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(pMiter));
  Abc_NtkForEachCo(pNtk, pObj, i) {
    const int d = Abc_ObjFaninId0(pObj);
    const int c = Abc_ObjFaninC0(pObj);
    Abc_Obj_t* pDiff = Abc_AigXor(pMan, Abc_ObjNotCond(mapC[d], c),
                                  Abc_ObjNotCond(mapD[d], c));
    pMu = Abc_AigOr(pMan, pMu, pDiff);
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), pMu);
  for (int u : cut.leaves) {
    Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), mapC[u]);
  }

  Abc_NtkAddDummyPiNames(pMiter);
  Abc_NtkAddDummyPoNames(pMiter);
  Abc_AigCleanup(pMan);
  return pMiter;
}

// Appends the literals that fix vars[0..] to the bits of value, MSB first.
void PushValue(std::vector<lit>& lits, const std::vector<int>& vars,
               unsigned value) {
  const int n = (int)vars.size();
  for (int j = 0; j < n; j++) {
    const int bit = (value >> (n - 1 - j)) & 1;
    lits.push_back(Abc_Var2Lit(vars[j], !bit));
  }
}

}  // namespace

bool Lsv_ComputeFlexibility(Abc_Ntk_t* pNtk, const Lsv_KlCut& cut,
                            std::vector<uint64_t>& masks) {
  const int n = (int)cut.leaves.size();
  const int m = (int)cut.roots.size();
  const unsigned nLeafValues = 1u << n;
  const unsigned nRootValues = 1u << m;
  const uint64_t allRootValues =
      nRootValues >= 64 ? ~0ull : ((1ull << nRootValues) - 1);
  masks.assign(nLeafValues, 0);

  Abc_Ntk_t* pMiter = BuildMiter(pNtk, cut);
  Aig_Man_t* pAig = Abc_NtkToDar(pMiter, 0, 0);
  // All 1 + n POs get free variables; none is asserted.
  Cnf_Dat_t* pCnf = Cnf_Derive(pAig, Aig_ManCoNum(pAig));
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);

  bool ok = true;
  if (pSat == nullptr) {
    // Cannot happen with no asserted output; if it did, no u is produced.
    for (unsigned u = 0; u < nLeafValues; u++) masks[u] = allRootValues;
  } else {
    const int nPis = Abc_NtkCiNum(pNtk);
    std::vector<int> rootVars, leafVars;
    for (int j = 0; j < m; j++) {
      rootVars.push_back(pCnf->pVarNums[Aig_ManCi(pAig, nPis + j)->Id]);
    }
    const int muVar = pCnf->pVarNums[Aig_ManCo(pAig, 0)->Id];
    for (int j = 0; j < n; j++) {
      leafVars.push_back(pCnf->pVarNums[Aig_ManCo(pAig, 1 + j)->Id]);
    }

    std::vector<lit> lits;
    for (unsigned u = 0; u < nLeafValues && ok; u++) {
      // Is u produced by some PI assignment?
      lits.clear();
      PushValue(lits, leafVars, u);
      int status = sat_solver_solve(pSat, lits.data(), lits.data() + lits.size(),
                                    0, 0, 0, 0);
      if (status == l_False) {
        masks[u] = allRootValues;  // satisfiability don't care
        continue;
      }
      if (status != l_True) {
        ok = false;
        break;
      }
      // c is allowed iff no PI assignment produces u and makes a PO differ.
      for (unsigned c = 0; c < nRootValues; c++) {
        lits.resize(n);
        PushValue(lits, rootVars, c);
        lits.push_back(Abc_Var2Lit(muVar, 0));
        status = sat_solver_solve(pSat, lits.data(),
                                  lits.data() + lits.size(), 0, 0, 0, 0);
        if (status == l_False) {
          masks[u] |= 1ull << c;
        } else if (status != l_True) {
          ok = false;
          break;
        }
      }
    }
    sat_solver_delete(pSat);
  }

  Cnf_DataFree(pCnf);
  Aig_ManStop(pAig);
  Abc_NtkDelete(pMiter);
  return ok;
}
