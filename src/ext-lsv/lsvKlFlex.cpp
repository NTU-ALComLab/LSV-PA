#include "lsvKlFlex.h"

#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

extern "C" {
Aig_Man_t *Abc_NtkToDar(Abc_Ntk_t *pNtk, int fExors, int fRegisters);
}

namespace
{

Abc_Obj_t *copyFanin(Abc_Obj_t *node, int index,
                     const std::vector<Abc_Obj_t *> &copies)
{
  return Abc_ObjNotCond(copies[Abc_ObjId(Abc_ObjFanin(node, index))],
                        Abc_ObjFaninC(node, index));
}

void addOutput(Abc_Ntk_t *network, Abc_Obj_t *driver)
{
  Abc_ObjAddFanin(Abc_NtkCreatePo(network), driver);
}

// Original: outputs U followed by Z, all unconstrained in CNF.
// Miter: outputs U followed by mu; PIs are X followed by forced root values p.
// All leaves are read from the original copy, even if they depend on a root.
Abc_Ntk_t *buildFlexNetwork(Abc_Ntk_t *original, const Lsv_KlCut &cut,
                           bool miter)
{
  Abc_Ntk_t *network = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  Abc_Aig_t *manager = static_cast<Abc_Aig_t *>(network->pManFunc);
  std::vector<Abc_Obj_t *> copy(Abc_NtkObjNumMax(original), nullptr);
  std::vector<Abc_Obj_t *> forced(copy.size(), nullptr);
  const int constId = Abc_ObjId(Abc_AigConst1(original));
  copy[constId] = forced[constId] = Abc_AigConst1(network);

  Abc_Obj_t *node;
  int i;
  Abc_NtkForEachPi(original, node, i)
    copy[Abc_ObjId(node)] = forced[Abc_ObjId(node)] = Abc_NtkCreatePi(network);
  if (miter)
    for (int root : cut.roots)
      forced[root] = Abc_NtkCreatePi(network);

  // Include dangling nodes too: a leaf/root need not drive an original PO.
  Vec_Ptr_t *nodes = Abc_NtkDfs(original, 1);
  Vec_PtrForEachEntry(Abc_Obj_t *, nodes, node, i)
  {
    const int id = Abc_ObjId(node);
    copy[id] = Abc_AigAnd(manager, copyFanin(node, 0, copy), copyFanin(node, 1, copy));
    // A forced root is replaced everywhere, including when roots are nested.
    if (miter && !forced[id])
      forced[id] = Abc_AigAnd(manager, copyFanin(node, 0, forced),
                             copyFanin(node, 1, forced));
  }
  Vec_PtrFree(nodes);

  for (int leaf : cut.leaves)
    addOutput(network, copy[leaf]);

  Abc_Obj_t *mu = Abc_ObjNot(Abc_AigConst1(network));
  Abc_NtkForEachPo(original, node, i)
  {
    Abc_Obj_t *value = copyFanin(node, 0, copy);
    if (miter)
      mu = Abc_AigOr(manager, mu,
                     Abc_AigXor(manager, value, copyFanin(node, 0, forced)));
    else
      addOutput(network, value);
  }
  if (miter)
    addOutput(network, mu);
  return network;
}

class FlexSat
{
public:
  explicit FlexSat(Abc_Ntk_t *network) : pNtk(network) {}
  FlexSat(const FlexSat &) = delete;
  FlexSat &operator=(const FlexSat &) = delete;

  ~FlexSat()
  {
    if (pSat)
      sat_solver_delete(pSat);
    if (pCnf)
      Cnf_DataFree(pCnf);
    if (pAig)
      Aig_ManStop(pAig);
    Abc_NtkDelete(pNtk);
  }

  bool initialize()
  {
    pAig = Abc_NtkToDar(pNtk, 0, 0);
    if (!pAig)
      return false;
    // Give every PO a variable without asserting any PO to 1. In particular,
    // mu must stay unconstrained for reachability and is assumed 1 for the miter.
    pCnf = Cnf_Derive(pAig, Aig_ManCoNum(pAig));
    if (!pCnf)
      return false;
    pSat = static_cast<sat_solver *>(Cnf_DataWriteIntoSolver(pCnf, 1, 0));
    return true;
  }

  int inputVariable(int index) const
  {
    return pCnf->pVarNums[Aig_ManCi(pAig, index)->Id];
  }

  int outputVariable(int index) const
  {
    return pCnf->pVarNums[Aig_ManCo(pAig, index)->Id];
  }

  int solve(std::vector<int> &assumptions)
  {
    if (!pSat)
      return l_False;
    return sat_solver_solve(pSat, assumptions.data(),
                            assumptions.data() + assumptions.size(), 0, 0, 0, 0);
  }

private:
  Abc_Ntk_t *pNtk;
  Aig_Man_t *pAig = nullptr;
  Cnf_Dat_t *pCnf = nullptr;
  sat_solver *pSat = nullptr;
};

void appendAssignment(std::vector<int> &assumptions, const Cut &variables,
                       unsigned assignment)
{
  for (std::size_t i = 0; i < variables.size(); ++i)
  {
    const bool value = (assignment >> (variables.size() - 1 - i)) & 1u;
    assumptions.push_back(Abc_Var2Lit(variables[i], !value));
  }
}

} // namespace

bool Lsv_ComputeKlFlex(Abc_Ntk_t *pNtk, const Lsv_KlCut &cut,
                       std::vector<unsigned> &masks)
{
  masks.clear();
  if (!pNtk || !Abc_NtkIsStrash(pNtk) || !Abc_NtkIsComb(pNtk) ||
      cut.leaves.size() > 6 || cut.roots.empty() || cut.roots.size() > 4)
    return false;

  FlexSat original(buildFlexNetwork(pNtk, cut, false));
  FlexSat miter(buildFlexNetwork(pNtk, cut, true));
  if (!original.initialize() || !miter.initialize())
    return false;

  Cut originalLeaves, miterLeaves, forcedRoots;
  for (std::size_t i = 0; i < cut.leaves.size(); ++i)
  {
    originalLeaves.push_back(original.outputVariable(static_cast<int>(i)));
    miterLeaves.push_back(miter.outputVariable(static_cast<int>(i)));
  }
  for (std::size_t i = 0; i < cut.roots.size(); ++i)
    forcedRoots.push_back(miter.inputVariable(Abc_NtkPiNum(pNtk) + static_cast<int>(i)));
  const int muVariable = miter.outputVariable(static_cast<int>(cut.leaves.size()));
  const unsigned rootAssignments = 1u << cut.roots.size();
  const unsigned fullMask = (1u << rootAssignments) - 1u;
  masks.assign(1u << cut.leaves.size(), 0);

  for (unsigned u = 0; u < masks.size(); ++u)
  {
    std::vector<int> assumptions;
    appendAssignment(assumptions, originalLeaves, u);
    const int reachable = original.solve(assumptions);
    if (reachable == l_Undef)
      return false;
    if (reachable == l_False)
    {
      masks[u] = fullMask;
      continue;
    }

    assumptions.clear();
    appendAssignment(assumptions, miterLeaves, u);
    assumptions.push_back(Abc_Var2Lit(muVariable, 0));
    const std::size_t leafAssumptions = assumptions.size();
    for (unsigned c = 0; c < rootAssignments; ++c)
    {
      assumptions.resize(leafAssumptions);
      appendAssignment(assumptions, forcedRoots, c);
      const int differs = miter.solve(assumptions);
      if (differs == l_Undef)
        return false;
      if (differs == l_False)
        masks[u] |= 1u << c;
    }
  }
  return true;
}

bool Lsv_RunKlFlex(Abc_Ntk_t *pNtk, int k, int l)
{
  std::vector<Lsv_KlCut> maximumCuts;
  if (!Lsv_FindMaxKlCuts(pNtk, k, l, maximumCuts))
    return false;
  for (const Lsv_KlCut &cut : maximumCuts)
  {
    std::vector<unsigned> masks;
    if (!Lsv_ComputeKlFlex(pNtk, cut, masks))
    {
      Abc_Print(-1, "KL cut flexibility SAT computation failed.\n");
      return false;
    }
    for (std::size_t i = 0; i < cut.roots.size(); ++i)
      printf("%s%d", i == 0 ? "" : " ", cut.roots[i]);
    printf(":");
    for (int leaf : cut.leaves)
      printf(" %d", leaf);
    printf(":");
    for (unsigned mask : masks)
      printf(" %X", mask);
    printf("\n");
  }
  return true;
}
