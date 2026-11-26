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

// Miter: outputs U followed by mu; PIs are X followed by forced root values p.
// All leaves are read from the original copy, even if they depend on a root.
Abc_Ntk_t *buildFlexNetwork(Abc_Ntk_t *original, const Lsv_KlCut &cut,
                           const Cut &topologicalNodes)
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
  for (int root : cut.roots)
    forced[root] = Abc_NtkCreatePi(network);

  for (int id : topologicalNodes)
  {
    node = Abc_NtkObj(original, id);
    copy[id] = Abc_AigAnd(manager, copyFanin(node, 0, copy), copyFanin(node, 1, copy));
    // A forced root is replaced everywhere, including when roots are nested.
    if (!forced[id])
      forced[id] = Abc_AigAnd(manager, copyFanin(node, 0, forced),
                             copyFanin(node, 1, forced));
  }

  for (int leaf : cut.leaves)
    addOutput(network, copy[leaf]);

  Abc_Obj_t *mu = Abc_ObjNot(Abc_AigConst1(network));
  Abc_NtkForEachPo(original, node, i)
  {
    mu = Abc_AigOr(manager, mu,
                   Abc_AigXor(manager, copyFanin(node, 0, copy),
                               copyFanin(node, 0, forced)));
  }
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

  int modelValue(int variable) const
  {
    return sat_solver_var_value(pSat, variable);
  }

  // Call immediately after UNSAT. U=u and mu=1 stay fixed, so only the root
  // assumptions present in the core need to be retained to prove other p's.
  unsigned allowedByCore(const Cut &rootVariables) const
  {
    unsigned coreMask = 0;
    unsigned coreValue = 0;
    if (pSat)
    {
      int *core = nullptr;
      const int count = sat_solver_final(pSat, &core);
      for (int i = 0; i < count; ++i)
        for (std::size_t root = 0; root < rootVariables.size(); ++root)
          if (Abc_Lit2Var(core[i]) == rootVariables[root])
          {
            const unsigned bit = 1u << (rootVariables.size() - 1 - root);
            coreMask |= bit;
            // ABC returns a conflict clause: each core literal is the
            // NEGATION of an assumption. A negated literal means p_i=1.
            if (Abc_LitIsCompl(core[i]))
              coreValue |= bit;
            break;
          }
    }

    unsigned allowed = 0;
    for (unsigned p = 0; p < (1u << rootVariables.size()); ++p)
      if ((p & coreMask) == coreValue)
        allowed |= 1u << p;
    // With no root assumptions in the core, every p is legal for this u.
    return allowed;
  }

  int solve(std::vector<int> &assumptions)
  {
    if (!pSat)
      return l_False;
    int unused;
    int *begin = assumptions.empty() ? &unused : assumptions.data();
    return sat_solver_solve(pSat, begin, begin + assumptions.size(), 0, 0, 0, 0);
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

// Simulate all <=16 forced root assignments together, with bit p holding the
// value under assignment p. Each SAT witness X can therefore refute many p's.
class FlexSimulation
{
public:
  FlexSimulation(Abc_Ntk_t *network, const Lsv_KlCut &cut, const Cut &order)
      : fullMask((1u << (1u << cut.roots.size())) - 1u),
        constId(Abc_ObjId(Abc_AigConst1(network))),
        original(Abc_NtkObjNumMax(network), 0), forced(original.size(), 0)
  {
    std::vector<char> isRoot(original.size(), false);
    for (std::size_t i = 0; i < cut.roots.size(); ++i)
    {
      const int root = cut.roots[i];
      isRoot[root] = true;
      for (unsigned p = 0; p < (1u << cut.roots.size()); ++p)
        if ((p >> (cut.roots.size() - 1 - i)) & 1u)
          forced[root] |= 1u << p;
    }

    for (int id : order)
    {
      Abc_Obj_t *node = Abc_NtkObj(network, id);
      nodes.push_back({id, static_cast<int>(Abc_ObjId(Abc_ObjFanin0(node))),
                       static_cast<int>(Abc_ObjId(Abc_ObjFanin1(node))),
                       Abc_ObjFaninC0(node) ? fullMask : 0u,
                       Abc_ObjFaninC1(node) ? fullMask : 0u,
                       isRoot[id] != 0});
    }
    Abc_Obj_t *node;
    int i;
    Abc_NtkForEachPi(network, node, i)
      inputs.push_back(Abc_ObjId(node));
    Abc_NtkForEachPo(network, node, i)
      outputs.push_back(Abc_ObjId(Abc_ObjFanin0(node)));

    // Bit u of each truth word is the original node's value when U=u.
    // Valid cuts block every root-to-PI path, so other PIs may be set to 0.
    std::vector<std::uint64_t> truth(original.size(), 0);
    std::vector<char> isLeaf(original.size(), false);
    truth[constId] = ~std::uint64_t(0);
    for (std::size_t leaf = 0; leaf < cut.leaves.size(); ++leaf)
    {
      const int id = cut.leaves[leaf];
      isLeaf[id] = true;
      for (unsigned u = 0; u < (1u << cut.leaves.size()); ++u)
        if ((u >> (cut.leaves.size() - 1 - leaf)) & 1u)
          truth[id] |= std::uint64_t(1) << u;
    }
    for (const Node &entry : nodes)
      if (!isLeaf[entry.id])
        truth[entry.id] = (entry.invert0 ? ~truth[entry.fanin0] : truth[entry.fanin0]) &
                         (entry.invert1 ? ~truth[entry.fanin1] : truth[entry.fanin1]);
    for (int root : cut.roots)
      rootTruths.push_back(truth[root]);
  }

  unsigned originalAssignment(unsigned u) const
  {
    unsigned p = 0;
    for (std::uint64_t truth : rootTruths)
      p = (p << 1) | static_cast<unsigned>((truth >> u) & 1u);
    return p;
  }

  unsigned invalidAssignments(const FlexSat &solver, const Cut &inputVariables)
  {
    original[constId] = forced[constId] = fullMask;
    for (std::size_t i = 0; i < inputs.size(); ++i)
      original[inputs[i]] = forced[inputs[i]] =
          solver.modelValue(inputVariables[i]) ? fullMask : 0u;
    for (const Node &node : nodes)
    {
      original[node.id] = (original[node.fanin0] ^ node.invert0) &
                          (original[node.fanin1] ^ node.invert1);
      if (!node.isRoot)
        forced[node.id] = (forced[node.fanin0] ^ node.invert0) &
                          (forced[node.fanin1] ^ node.invert1);
    }
    unsigned invalid = 0;
    // PO edge complements are identical in the two copies and cancel in XOR.
    for (int driver : outputs)
      invalid |= original[driver] ^ forced[driver];
    return invalid;
  }

private:
  struct Node
  {
    int id;
    int fanin0;
    int fanin1;
    unsigned invert0;
    unsigned invert1;
    bool isRoot;
  };
  unsigned fullMask;
  int constId;
  std::vector<Node> nodes;
  Cut inputs;
  Cut outputs;
  std::vector<unsigned> original;
  std::vector<unsigned> forced;
  std::vector<std::uint64_t> rootTruths;
};

} // namespace

bool Lsv_ComputeKlFlex(Abc_Ntk_t *pNtk, const Lsv_KlCut &cut,
                       std::vector<unsigned> &masks)
{
  masks.clear();
  if (!pNtk || !Abc_NtkIsStrash(pNtk) || !Abc_NtkIsComb(pNtk) ||
      cut.leaves.size() > 6 || cut.roots.empty() || cut.roots.size() > 4)
    return false;

  // Reuse one topological order for construction, truth tables and simulation.
  Cut topologicalNodes;
  Vec_Ptr_t *dfs = Abc_NtkDfs(pNtk, 1);
  Abc_Obj_t *node;
  int index;
  Vec_PtrForEachEntry(Abc_Obj_t *, dfs, node, index)
    topologicalNodes.push_back(Abc_ObjId(node));
  Vec_PtrFree(dfs);

  const unsigned rootAssignments = 1u << cut.roots.size();
  const unsigned fullMask = (1u << rootAssignments) - 1u;
  Abc_Ntk_t *miterNetwork = buildFlexNetwork(pNtk, cut, topologicalNodes);
  // Structural hashing may prove the difference output identically zero.
  if (Abc_ObjChild0(Abc_NtkPo(miterNetwork, static_cast<int>(cut.leaves.size()))) ==
      Abc_ObjNot(Abc_AigConst1(miterNetwork)))
  {
    masks.assign(1u << cut.leaves.size(), fullMask);
    Abc_NtkDelete(miterNetwork);
    return true;
  }
  FlexSat miter(miterNetwork);
  if (!miter.initialize())
    return false;

  FlexSimulation simulation(pNtk, cut, topologicalNodes);
  Cut miterLeaves, forcedRoots, originalInputs;
  bool allLeavesArePis = true;
  for (std::size_t i = 0; i < cut.leaves.size(); ++i)
  {
    miterLeaves.push_back(miter.outputVariable(static_cast<int>(i)));
    allLeavesArePis &= Abc_ObjIsPi(Abc_NtkObj(pNtk, cut.leaves[i])) != 0;
  }
  for (int i = 0; i < Abc_NtkPiNum(pNtk); ++i)
    originalInputs.push_back(miter.inputVariable(i));
  for (std::size_t i = 0; i < cut.roots.size(); ++i)
    forcedRoots.push_back(miter.inputVariable(Abc_NtkPiNum(pNtk) + static_cast<int>(i)));
  const int muVariable = miter.outputVariable(static_cast<int>(cut.leaves.size()));
  masks.assign(1u << cut.leaves.size(), 0);

  for (unsigned u = 0; u < masks.size(); ++u)
  {
    std::vector<int> assumptions;
    assumptions.reserve(cut.leaves.size() + cut.roots.size() + 1);
    appendAssignment(assumptions, miterLeaves, u);
    // Original root values always preserve the network for this leaf value.
    masks[u] = 1u << simulation.originalAssignment(u);
    unsigned invalid = 0;
    if (!allLeavesArePis)
    {
      // The same miter checks reachability with mu and p unconstrained.
      const int reachable = miter.solve(assumptions);
      if (reachable == l_Undef)
        return false;
      if (reachable == l_False)
      {
        masks[u] = fullMask;
        continue;
      }
      if (rootAssignments > 2)
        invalid = simulation.invalidAssignments(miter, originalInputs);
    }

    assumptions.push_back(Abc_Var2Lit(muVariable, 0));
    const std::size_t leafAssumptions = assumptions.size();
    for (unsigned c = 0; c < rootAssignments; ++c)
    {
      const unsigned bit = 1u << c;
      if ((masks[u] | invalid) & bit)
        continue;
      assumptions.resize(leafAssumptions);
      appendAssignment(assumptions, forcedRoots, c);
      const int differs = miter.solve(assumptions);
      if (differs == l_Undef)
        return false;
      if (differs == l_False)
      {
        masks[u] |= bit;
        if ((masks[u] | invalid) != fullMask)
        {
          const unsigned allowed = miter.allowedByCore(forcedRoots);
          assert(allowed & bit);
          assert((allowed & invalid) == 0);
          masks[u] |= allowed;
        }
      }
      else
      {
        invalid |= bit;
        // Simulate a witness only if another unknown p can benefit from it.
        if ((masks[u] | invalid) != fullMask)
          invalid |= simulation.invalidAssignments(miter, originalInputs);
      }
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
