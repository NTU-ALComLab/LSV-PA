#include "lsvKlFlex.h"
#include "lsvCuts.h"

#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <utility>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

using CutKey = std::array<int, 12>;  // Root count, leaf count, up to 4 roots, up to 6 leaves.
struct CutKeyHash {
  size_t operator()(const CutKey& key) const {
    size_t hash = 0;
    for (int id : key)
      hash ^= static_cast<size_t>(id) + size_t{0x9e3779b9} + (hash << 6) +
              (hash >> 2);
    return hash;
  }
};

class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* ntk, int k, int l, const Lsv_CutTable& cuts)
      : ntk_(ntk), k_(k), l_(l), cuts_(cuts),
        leaf_mark_(Abc_NtkObjNumMax(ntk)),
        root_mark_(Abc_NtkObjNumMax(ntk)),
        interior_mark_(Abc_NtkObjNumMax(ntk)),
        visited_(Abc_NtkObjNumMax(ntk)),
        status_(Abc_NtkObjNumMax(ntk)) {
    Abc_Obj_t* node;
    int i;
    Abc_NtkForEachNode(ntk_, node, i) {
      if (Abc_AigNodeIsAnd(node)) roots_.push_back(Abc_ObjId(node));
    }
    seen_.reserve(1024);
  }

  std::vector<Lsv_KlCut> Run() {
    std::vector<int> roots;
    Lsv_Cut leaves;
    Extend(roots, leaves, 0);
    return std::move(maximum_);
  }

 private:
  // -1: an uncovered PI, 0: a constant-only branch, 1: reaches a leaf.
  // Memoization also prevents reconvergent paths from duplicating the interior.
  int Visit(int id, int removed_leaf, std::vector<int>* interior) {
    if (leaf_mark_[id] == candidate_ && id != removed_leaf) return 1;
    Abc_Obj_t* node = Abc_NtkObj(ntk_, id);
    if (Abc_AigNodeIsConst(node)) return 0;
    if (Abc_ObjIsPi(node)) return -1;
    if (visited_[id] == traversal_) return status_[id];
    visited_[id] = traversal_;
    int first = Visit(Abc_ObjFaninId0(node), removed_leaf, interior);
    if (first < 0) return status_[id] = -1;
    int second = Visit(Abc_ObjFaninId1(node), removed_leaf, interior);
    if (second < 0) return status_[id] = -1;
    int reaches_leaf = first || second;
    if (interior && reaches_leaf && root_mark_[id] != candidate_)
      interior->push_back(id);
    return status_[id] = reaches_leaf;
  }

  bool Covered(const std::vector<int>& roots, int removed_leaf,
               std::vector<int>* interior = nullptr) {
    ++traversal_;
    for (int id : roots)
      if (Visit(id, removed_leaf, interior) < 0) return false;
    return true;
  }

  bool Validate(Lsv_KlCut& cut) {
    ++candidate_;
    for (int id : cut.leaves) leaf_mark_[id] = candidate_;
    for (int id : cut.roots) root_mark_[id] = candidate_;

    // K2 follows from construction, but this traversal also finds precisely the
    // nodes on root-to-leaf paths. Another root is traversed, not a stopping point.
    if (!Covered(cut.roots, -1, &cut.interior)) return false;
    // K3: removing any leaf must expose a path to a PI.
    for (int id : cut.leaves)
      if (Covered(cut.roots, id)) return false;

    for (int id : cut.interior) interior_mark_[id] = candidate_;
    // K4 applies only to interior nodes: leaves and roots may have outside uses.
    for (int id : cut.interior) {
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(ntk_, id), fanout, i) {
        int out = Abc_ObjId(fanout);
        if (Abc_ObjIsPo(fanout) ||
            (interior_mark_[out] != candidate_ && root_mark_[out] != candidate_))
          return false;
      }
    }
    std::sort(cut.interior.begin(), cut.interior.end());
    return true;
  }

  void Extend(std::vector<int>& roots, const Lsv_Cut& leaves, int next) {
    if (!roots.empty()) {
      CutKey key = {};
      key[0] = static_cast<int>(roots.size());
      key[1] = leaves.cut_size;
      std::copy(roots.begin(), roots.end(), key.begin() + 2);
      std::copy(leaves.cut_nodes, leaves.cut_nodes + leaves.cut_size,
                key.begin() + 6);
      if (!seen_.insert(key).second) return;

      Lsv_KlCut cut;
      cut.roots = roots;
      cut.leaves.assign(leaves.cut_nodes, leaves.cut_nodes + leaves.cut_size);
      if (Validate(cut) && cut.size() >= best_size_) {
        if (cut.size() > best_size_) {
          best_size_ = cut.size();
          maximum_.clear();
        }
        maximum_.push_back(std::move(cut));
      }
    }
    if (static_cast<int>(roots.size()) == l_) return;

    // Failure of K3 or K4 above does not prevent an extension from being valid.
    for (int i = next; i < static_cast<int>(roots_.size()); ++i) {
      int root = roots_[i];
      roots.push_back(root);
      for (const Lsv_Cut& single : cuts_[root]) {
        Lsv_Cut merged;
        if (!Lsv_CutMerge(leaves, single, k_, merged)) continue;
        bool disjoint = true;
        for (int id : roots) {
          if (std::binary_search(merged.cut_nodes,
                                 merged.cut_nodes + merged.cut_size, id)) {
            disjoint = false;
            break;
          }
        }
        // Together with the size limits and AND root selection, this is K1.
        if (disjoint) Extend(roots, merged, i + 1);
      }
      roots.pop_back();
    }
  }

  Abc_Ntk_t* ntk_;
  int k_, l_;
  const Lsv_CutTable& cuts_;
  std::vector<int> roots_;
  std::vector<size_t> leaf_mark_, root_mark_, interior_mark_, visited_;
  std::vector<int> status_;
  size_t candidate_ = 0, traversal_ = 0;
  int best_size_ = -1;
  std::unordered_set<CutKey, CutKeyHash> seen_;
  std::vector<Lsv_KlCut> maximum_;
};

// Temporary PI order: X, p. PO order: mu, original-copy leaves U.
Abc_Ntk_t* BuildMiter(Abc_Ntk_t* ntk, const Lsv_KlCut& cut) {
  Abc_Ntk_t* miter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  miter->pName = Extra_UtilStrsav("lsv_kl_miter");
  auto* manager = static_cast<Abc_Aig_t*>(miter->pManFunc);
  std::vector<Abc_Obj_t*> original(Abc_NtkObjNumMax(ntk), nullptr);
  std::vector<Abc_Obj_t*> forced(original.size(), nullptr);
  int constant = Abc_ObjId(Abc_AigConst1(ntk));
  original[constant] = forced[constant] = Abc_AigConst1(miter);
  Abc_Obj_t* node;
  int i;
  Abc_NtkForEachPi(ntk, node, i) {
    original[Abc_ObjId(node)] = forced[Abc_ObjId(node)] = Abc_NtkCreatePi(miter);
  }
  for (int id : cut.roots) forced[id] = Abc_NtkCreatePi(miter);

  Vec_Ptr_t* nodes = Abc_NtkDfs(ntk, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, nodes, node, i) {
    int id = Abc_ObjId(node);
    int a = Abc_ObjFaninId0(node), b = Abc_ObjFaninId1(node);
    original[id] = Abc_AigAnd(manager,
        Abc_ObjNotCond(original[a], Abc_ObjFaninC0(node)),
        Abc_ObjNotCond(original[b], Abc_ObjFaninC1(node)));
    if (!forced[id]) {
      forced[id] = Abc_AigAnd(manager,
          Abc_ObjNotCond(forced[a], Abc_ObjFaninC0(node)),
          Abc_ObjNotCond(forced[b], Abc_ObjFaninC1(node)));
    }
  }
  Vec_PtrFree(nodes);

  Abc_Obj_t* mismatch = Abc_ObjNot(Abc_AigConst1(miter));
  Abc_NtkForEachPo(ntk, node, i) {
    int driver = Abc_ObjFaninId0(node);
    Abc_Obj_t* a = Abc_ObjNotCond(original[driver], Abc_ObjFaninC0(node));
    Abc_Obj_t* b = Abc_ObjNotCond(forced[driver], Abc_ObjFaninC0(node));
    mismatch = Abc_AigOr(manager, mismatch, Abc_AigXor(manager, a, b));
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(miter), mismatch);
  for (int id : cut.leaves)
    Abc_ObjAddFanin(Abc_NtkCreatePo(miter), original[id]);
  return miter;
}

// Own all temporary SAT objects so every return path releases them.
struct SatMiter {
  Abc_Ntk_t* network = nullptr;
  Aig_Man_t* aig = nullptr;
  Cnf_Dat_t* cnf = nullptr;
  sat_solver* solver = nullptr;
  ~SatMiter() {
    if (solver) sat_solver_delete(solver);
    if (cnf) Cnf_DataFree(cnf);
    if (aig) Aig_ManStop(aig);
    if (network) Abc_NtkDelete(network);
  }
};

int Solve(sat_solver* solver, std::vector<int>& assumptions) {
  int* begin = assumptions.empty() ? nullptr : assumptions.data();
  int* end = assumptions.empty() ? nullptr : begin + assumptions.size();
  return sat_solver_solve(solver, begin, end, 0, 0, 0, 0);
}

bool ComputeFlexibility(Abc_Ntk_t* ntk, const Lsv_KlCut& cut,
                        std::vector<uint32_t>& masks) {
  SatMiter sat;
  sat.network = BuildMiter(ntk, cut);
  sat.aig = Abc_NtkToDar(sat.network, 0, 0);
  if (!sat.aig) return false;
  // All outputs must remain free; mu=1 is an assumption only for mismatch queries.
  sat.cnf = Cnf_Derive(sat.aig, Aig_ManCoNum(sat.aig));
  if (!sat.cnf) return false;
  sat.solver = static_cast<sat_solver*>(Cnf_DataWriteIntoSolver(sat.cnf, 1, 0));
  if (!sat.solver) return false;

  int n = static_cast<int>(cut.leaves.size());
  int m = static_cast<int>(cut.roots.size());
  std::vector<int> leaf_vars(n), root_vars(m);
  for (int j = 0; j < n; ++j)
    leaf_vars[j] = sat.cnf->pVarNums[Aig_ManCo(sat.aig, j + 1)->Id];
  for (int j = 0; j < m; ++j)
    root_vars[j] = sat.cnf->pVarNums[
        Aig_ManCi(sat.aig, Abc_NtkPiNum(ntk) + j)->Id];
  int mismatch_var = sat.cnf->pVarNums[Aig_ManCo(sat.aig, 0)->Id];
  if (mismatch_var < 0 ||
      std::find(leaf_vars.begin(), leaf_vars.end(), -1) != leaf_vars.end() ||
      std::find(root_vars.begin(), root_vars.end(), -1) != root_vars.end())
    return false;

  masks.assign(1 << n, 0);
  std::vector<int> assumptions;
  assumptions.reserve(n + m + 1);
  for (int u = 0; u < (1 << n); ++u) {
    assumptions.clear();
    for (int j = 0; j < n; ++j) {
      int bit = (u >> (n - 1 - j)) & 1;
      assumptions.push_back(Abc_Var2Lit(leaf_vars[j], !bit));
    }
    int result = Solve(sat.solver, assumptions);
    if (result == l_Undef) return false;
    if (result == l_False) {
      masks[u] = (uint32_t{1} << (1 << m)) - 1;
      continue;
    }
    for (int c = 0; c < (1 << m); ++c) {
      assumptions.resize(n);
      for (int j = 0; j < m; ++j) {
        int bit = (c >> (m - 1 - j)) & 1;
        assumptions.push_back(Abc_Var2Lit(root_vars[j], !bit));
      }
      assumptions.push_back(Abc_Var2Lit(mismatch_var, 0));
      result = Solve(sat.solver, assumptions);
      if (result == l_Undef) return false;
      if (result == l_False) masks[u] |= uint32_t{1} << c;
    }
  }
  return true;
}

void PrintFlexibility(const Lsv_KlCut& cut, const std::vector<uint32_t>& masks) {
  for (int i = 0; i < static_cast<int>(cut.roots.size()); ++i)
    std::printf(i == 0 ? "%d" : " %d", cut.roots[i]);
  std::printf(":");
  for (int id : cut.leaves) std::printf(" %d", id);
  std::printf(":");
  for (uint32_t mask : masks)
    std::printf(" %X", static_cast<unsigned int>(mask));
  std::printf("\n");
}

}  // namespace

int Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  std::vector<Lsv_KlCut> maximum_cuts;
  {
    Lsv_CutTable cuts;
    Lsv_NtkEnumerateCuts(pNtk, k, cuts);
    KlEnumerator enumerator(pNtk, k, l, cuts);
    maximum_cuts = enumerator.Run();
  }  // Release enumeration tables and deduplication storage before SAT solving.
  // Compute before printing, so an error cannot leave a partial answer.
  std::vector<std::vector<uint32_t>> results(maximum_cuts.size());
  for (int i = 0; i < static_cast<int>(maximum_cuts.size()); ++i) {
    if (!ComputeFlexibility(pNtk, maximum_cuts[i], results[i])) {
      Abc_Print(-1, "KL flexibility computation failed.\n");
      return 1;
    }
  }
  for (int i = 0; i < static_cast<int>(maximum_cuts.size()); ++i)
    PrintFlexibility(maximum_cuts[i], results[i]);
  return 0;
}
