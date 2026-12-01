#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <vector>

#include "bdd/cudd/cudd.h"
#include "sat/bsat/satSolver.h"

#include <map>
#include <set>
#include <utility>

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);

static int Lsv_CommandCutTT(Abc_Frame_t* frame, int argc, char** argv);

static int Lsv_CommandCutBDDSize(Abc_Frame_t* frame, int argc, char** argv);

static int Lsv_CommandKLFlex(Abc_Frame_t* frame, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);

  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTT, 0);

  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBDDSize, 0);

  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKLFlex, 0);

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

struct MyCut { std::vector<int> leaves; };
using CutList = std::vector<MyCut>;

static MyCut MergeCuts(const MyCut& a, const MyCut& b) {
  MyCut out;
  std::set_union(a.leaves.begin(), a.leaves.end(), b.leaves.begin(),
                 b.leaves.end(), std::back_inserter(out.leaves));
  return out;
}

static bool HasCut(const CutList& cuts, const MyCut& candidate) {
  for (const MyCut& cut : cuts)
    if (cut.leaves == candidate.leaves) return true;
  return false;
}

static bool IsSubset(const MyCut& a, const MyCut& b) {
  return std::includes(b.leaves.begin(), b.leaves.end(),
                       a.leaves.begin(), a.leaves.end());
}

static void BuildCuts(Abc_Obj_t* node, int k,
                      std::vector<CutList>& all,
                      std::vector<unsigned char>& visited) {
  const int id = Abc_ObjId(node);
  if (visited[id]) return;
  visited[id] = 1;
  all[id].push_back(MyCut{{id}});
  if (!Abc_ObjIsNode(node)) return;

  Abc_Obj_t* left = Abc_ObjFanin0(node);
  Abc_Obj_t* right = Abc_ObjFanin1(node);
  BuildCuts(left, k, all, visited);
  BuildCuts(right, k, all, visited);

  for (const MyCut& a : all[Abc_ObjId(left)]) {
    for (const MyCut& b : all[Abc_ObjId(right)]) {
      MyCut merged = MergeCuts(a, b);
      if (merged.leaves.size() > static_cast<size_t>(k)) continue;
      if (HasCut(all[id], merged)) continue;

      bool dominated = false;
      for (size_t j = 1; j < all[id].size(); ++j) {
        if (IsSubset(all[id][j], merged)) {
          dominated = true;
          break;
        }
      }
      if (dominated) continue;

      for (size_t j = 1; j < all[id].size();) {
        if (IsSubset(merged, all[id][j])) {
          all[id].erase(all[id].begin() + j);
        } else {
          ++j;
        }
      }
      all[id].push_back(merged);
    }
  }
}

static bool EvaluateNode(Abc_Obj_t* node, const MyCut& cut, unsigned assignment) {
  int id = Abc_ObjId(node);
  auto it = std::lower_bound(cut.leaves.begin(), cut.leaves.end(), id);
  if (it != cut.leaves.end() && *it == id) {
    unsigned position = static_cast<unsigned>(it - cut.leaves.begin());
    unsigned shift = static_cast<unsigned>(cut.leaves.size()) - 1 - position;
    return ((assignment >> shift) & 1u) != 0;
  }

  if (!Abc_ObjIsNode(node))
    return false;
  bool a = EvaluateNode(Abc_ObjFanin0(node), cut, assignment);
  bool b = EvaluateNode(Abc_ObjFanin1(node), cut, assignment);
  if (Abc_ObjFaninC0(node)) a = !a;
  if (Abc_ObjFaninC1(node)) b = !b;
  return a && b;
}

static uint64_t GenerateTruthTable(Abc_Obj_t* root, const MyCut& cut) {
  uint64_t table = 0;
  unsigned count = 1u << cut.leaves.size(); 
  for (unsigned assignment = 0; assignment < count; ++assignment)
    if (EvaluateNode(root, cut, assignment))
      table |= (UINT64_C(1) << assignment);
  return table;
}

static DdNode* BuildBDD(DdManager* manager, uint64_t table, int numVars, int level, unsigned assignment) {

  if (level == numVars) {

    bool value = ((table >> assignment) & UINT64_C(1)) != 0;

    DdNode* terminal = value ? Cudd_ReadOne(manager) : Cudd_ReadLogicZero(manager);

    Cudd_Ref(terminal);

    return terminal;
  }

  unsigned bit = 1u << (numVars - 1 - level);

  DdNode* low = BuildBDD(manager, table, numVars, level + 1, assignment);

  if (low == nullptr)
    return nullptr;

  DdNode* high = BuildBDD(manager, table, numVars, level + 1, assignment | bit);

  if (high == nullptr) {
    Cudd_RecursiveDeref(manager, low);
    return nullptr;
  }

  DdNode* variable = Cudd_bddIthVar(manager, level);

  DdNode* result = nullptr;

  if (variable != nullptr) {
    result = Cudd_bddIte(manager, variable, high, low);
  }

  if (result != nullptr)
    Cudd_Ref(result);

  Cudd_RecursiveDeref(manager, low);
  Cudd_RecursiveDeref(manager, high);

  return result;
}

static int GenerateBDDSize(DdManager* manager, Abc_Obj_t* root, const MyCut& cut) {

  uint64_t table = GenerateTruthTable(root, cut);

  const int numVars = static_cast<int>(cut.leaves.size());

  DdNode* bdd = BuildBDD(manager, table, numVars, 0, 0);

  if (bdd == nullptr)
    return -1;

  int size = Cudd_DagSize(bdd);

  Cudd_RecursiveDeref(manager, bdd);

  return size;
}

static int RunCutCommand(Abc_Frame_t* frame, int argc, char** argv, bool isBDD) {

  if (argc != 2) {

    if (isBDD) {
      Abc_Print(-2, "usage: lsv_cut_bddsize <k>  (2 <= k <= 6)\n");
    } else {
      Abc_Print(-2, "usage: lsv_cut_tt <k>  (2 <= k <= 6)\n");
    }

    return 1;
  }

  char* end = nullptr;
  long kLong = strtol(argv[1], &end, 10);

  if (!argv[1][0] || *end != '\0' || kLong < 2 || kLong > 6) {

    Abc_Print(-1, "k must be an integer between 2 and 6.\n");

    return 1;
  }

  int k = static_cast<int>(kLong);

  Abc_Ntk_t* ntk = Abc_FrameReadNtk(frame);

  if (ntk == nullptr) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }

  if (!Abc_NtkIsStrash(ntk)) {
    Abc_Print(-1, "Network must be a strashed AIG. Run strash first.\n");

    return 1;
  }

  const int n = Abc_NtkObjNumMax(ntk);

  std::vector<CutList> all(n);
  std::vector<unsigned char> visited(n, 0);

  Abc_Obj_t* node;
  int i;

  Abc_NtkForEachNode(ntk, node, i) {
    BuildCuts(node, k, all, visited);
  }

  DdManager* manager = nullptr;

  if (isBDD) {

    manager = Cudd_Init(k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);

    if (manager == nullptr) {
      Abc_Print(-1, "Failed to initialize CUDD manager.\n");

      return 1;
    }
  }

  bool failed = false;

  Abc_NtkForEachNode(ntk, node, i) {

    const int rootId = Abc_ObjId(node);

    for (const MyCut& cut : all[rootId]) {

      if (isBDD) {

        int size = GenerateBDDSize(manager, node, cut);

        if (size < 0) {
          Abc_Print(-1, "Failed to build BDD.\n");
          failed = true;
          break;
        }

        printf("%d:", rootId);

        for (int id : cut.leaves) {
          printf(" %d", id);
        }

        printf(": %d\n", size);

      } else {

        uint64_t table = GenerateTruthTable(node, cut);

        printf("%d:", rootId);

        for (int id : cut.leaves) {
          printf(" %d", id);
        }

        printf(": %llX\n",
               (unsigned long long)table);
      }
    }

    if (failed)
      break;
  }

  if (manager != nullptr) {
    Cudd_Quit(manager);
  }

  return failed ? 1 : 0;
}

static int Lsv_CommandCutTT(Abc_Frame_t* frame, int argc, char** argv) {

  return RunCutCommand(frame, argc, argv, false);
}

static int Lsv_CommandCutBDDSize(Abc_Frame_t* frame, int argc, char** argv) {

  return RunCutCommand( frame, argc, argv, true);
}


// ============================================================================
// PA2: lsv_kl_flex <k> <l>
// ============================================================================

namespace {

struct KLContext {
  Abc_Ntk_t* ntk = nullptr;
  int k = 0, l = 0;
  std::vector<CutList> cuts;  // k-feasible cuts from PA1 (index 0 = trivial)
  std::vector<int> andIds;    // AND node IDs, ascending

  // Stamp-based marks (we never touch ABC's trav IDs or pCopy).
  // Per candidate: V, U, visited, interior share stamp `cs`.
  std::vector<int> mV, mU, mVis, mInt;
  int cs = 0;
  // Leaf-path DFS uses its own stamp.
  std::vector<int> mDfs;
  int ds = 0;

  int maxSize = 0;
  std::set<std::pair<std::vector<int>, std::vector<int>>> best;  // (V, U)
};

static bool SortedContains(const std::vector<int>& v, int x) {
  return std::binary_search(v.begin(), v.end(), x);
}

// (K3, second half) leaf u has a path to a PI that touches no other leaf.
static bool LeafHasFreePath(KLContext& C, Abc_Obj_t* u) {
  if (Abc_ObjIsCi(u)) return true;
  ++C.ds;
  std::vector<Abc_Obj_t*> stk;
  Abc_Obj_t* f;
  int i;
  Abc_ObjForEachFanin(u, f, i) stk.push_back(f);
  while (!stk.empty()) {
    Abc_Obj_t* w = stk.back();
    stk.pop_back();
    int id = Abc_ObjId(w);
    if (C.mDfs[id] == C.ds) continue;
    C.mDfs[id] = C.ds;
    if (C.mU[id] == C.cs) continue;  // another leaf blocks this path
    if (Abc_ObjIsCi(w)) return true;
    if (!Abc_ObjIsNode(w)) continue;  // constant node: no PI below
    Abc_ObjForEachFanin(w, f, i) stk.push_back(f);
  }
  return false;
}

// Check (K1)-(K4) for (U, V). Returns cut size, or -1 if not a KL cut.
static int CheckKLCut(KLContext& C, const std::vector<int>& V,
                      const std::vector<int>& U) {
  if (V.empty() || (int)V.size() > C.l || (int)U.size() > C.k) return -1;
  ++C.cs;
  for (int v : V) C.mV[v] = C.cs;
  for (int u : U) {
    if (C.mV[u] == C.cs) return -1;  // U and V must be disjoint
    C.mU[u] = C.cs;
  }

  // (K2) traversal from V toward PIs, stopping at leaves.
  std::vector<int> interior;
  std::vector<Abc_Obj_t*> stk;
  for (int v : V) stk.push_back(Abc_NtkObj(C.ntk, v));
  while (!stk.empty()) {
    Abc_Obj_t* w = stk.back();
    stk.pop_back();
    int id = Abc_ObjId(w);
    if (C.mVis[id] == C.cs) continue;
    C.mVis[id] = C.cs;
    if (C.mU[id] == C.cs) continue;    // reached a leaf
    if (Abc_ObjIsCi(w)) return -1;     // reached a PI not in U
    if (!Abc_ObjIsNode(w)) continue;   // constant node
    if (C.mV[id] != C.cs) {
      C.mInt[id] = C.cs;
      interior.push_back(id);
    }
    Abc_Obj_t* f;
    int i;
    Abc_ObjForEachFanin(w, f, i) stk.push_back(f);
  }

  // (K3) every leaf is reached and has a free path below it.
  for (int u : U) {
    if (C.mVis[u] != C.cs) return -1;
    if (!LeafHasFreePath(C, Abc_NtkObj(C.ntk, u))) return -1;
  }

  // (K4) interior is fanout-free.
  for (int id : interior) {
    Abc_Obj_t* w = Abc_NtkObj(C.ntk, id);
    Abc_Obj_t* fo;
    int i;
    Abc_ObjForEachFanout(w, fo, i) {
      if (Abc_ObjIsCo(fo)) return -1;
      int fid = Abc_ObjId(fo);
      if (C.mInt[fid] != C.cs && C.mV[fid] != C.cs) return -1;
    }
  }
  return (int)(V.size() + interior.size());
}

static void RecordCandidate(KLContext& C, const std::vector<int>& V,
                            const std::vector<int>& U) {
  int size = CheckKLCut(C, V, U);
  if (size < 0 || size < C.maxSize) return;
  if (size > C.maxSize) {
    C.maxSize = size;
    C.best.clear();
  }
  C.best.insert({V, U});
}

static bool HasBlockedLeaf(KLContext& C, const std::vector<int>& U) {
  ++C.cs;
  for (int u : U) C.mU[u] = C.cs;
  for (int u : U)
    if (!LeafHasFreePath(C, Abc_NtkObj(C.ntk, u))) return true;
  return false;
}

// One candidate (root, cut) pair. `cone` is every node reachable from the
// root without passing a leaf of the cut (root included, leaves excluded).
// When a KL cut picks this cut for this root, the nodes it contributes to
// the size all lie in `cone`, so |cone| bounds the root's contribution.
struct KLItem {
  int root;
  const std::vector<int>* leaves;
  std::vector<int> cone;  // ascending
};

static std::vector<int> ComputeCone(KLContext& C, Abc_Obj_t* root,
                                    const std::vector<int>& leaves) {
  ++C.ds;
  for (int u : leaves) C.mDfs[u] = C.ds;
  std::vector<int> cone;
  std::vector<Abc_Obj_t*> stk{root};
  while (!stk.empty()) {
    Abc_Obj_t* w = stk.back();
    stk.pop_back();
    int id = Abc_ObjId(w);
    if (C.mDfs[id] == C.ds) continue;
    C.mDfs[id] = C.ds;
    if (!Abc_ObjIsNode(w)) continue;
    cone.push_back(id);
    Abc_Obj_t* f;
    int i;
    Abc_ObjForEachFanin(w, f, i) stk.push_back(f);
  }
  std::sort(cone.begin(), cone.end());
  return cone;
}

// Branch and bound over items sorted by cone size (descending). A KL cut
// built from the chosen items has size <= |union of their cones|, so with
// r more roots allowed, extending from item j gains at most r * |cone_j|.
// Combinations are generated once each: item indices strictly increase.
static void EnumerateKL(KLContext& C, const std::vector<KLItem>& items,
                        size_t start, std::vector<int>& V,
                        const std::vector<int>& U,
                        const std::vector<int>& coneUnion) {
  const int r = C.l - (int)V.size();
  for (size_t j = start; j < items.size(); ++j) {
    const KLItem& it = items[j];
    if ((int)(coneUnion.size() + r * it.cone.size()) < C.maxSize) break;
    if (std::find(V.begin(), V.end(), it.root) != V.end()) continue;
    if (SortedContains(U, it.root)) continue;  // root already a leaf
    const std::vector<int>& lv = *it.leaves;
    bool hitsRoot = false;
    for (int v : V)
      if (SortedContains(lv, v)) { hitsRoot = true; break; }
    if (hitsRoot) continue;
    std::vector<int> merged;
    merged.reserve(U.size() + lv.size());
    std::set_union(U.begin(), U.end(), lv.begin(), lv.end(),
                   std::back_inserter(merged));
    if ((int)merged.size() > C.k) continue;
    // If some leaf has no path to a PI avoiding the other leaves, (K3)
    // fails for this U and every superset of it.
    if (HasBlockedLeaf(C, merged)) continue;
    std::vector<int> cu;
    cu.reserve(coneUnion.size() + it.cone.size());
    std::set_union(coneUnion.begin(), coneUnion.end(), it.cone.begin(),
                   it.cone.end(), std::back_inserter(cu));
    V.push_back(it.root);
    std::vector<int> sortedV(V);
    std::sort(sortedV.begin(), sortedV.end());
    RecordCandidate(C, sortedV, merged);
    if ((int)V.size() < C.l) EnumerateKL(C, items, j + 1, V, merged, cu);
    V.pop_back();
  }
}

// Topological order of all objects reachable from COs and all AND nodes.
static std::vector<Abc_Obj_t*> TopoOrder(Abc_Ntk_t* ntk) {
  std::vector<Abc_Obj_t*> order;
  std::vector<char> state(Abc_NtkObjNumMax(ntk), 0);
  Abc_Obj_t* obj;
  int i;
  Abc_NtkForEachObj(ntk, obj, i) {
    if (Abc_ObjIsCo(obj) || state[Abc_ObjId(obj)]) continue;
    std::vector<std::pair<Abc_Obj_t*, int>> stk{{obj, 0}};
    state[Abc_ObjId(obj)] = 1;
    while (!stk.empty()) {
      Abc_Obj_t* w = stk.back().first;
      int& next = stk.back().second;
      if (Abc_ObjIsNode(w) && next < Abc_ObjFaninNum(w)) {
        Abc_Obj_t* f = Abc_ObjFanin(w, next++);
        if (!state[Abc_ObjId(f)]) {
          state[Abc_ObjId(f)] = 1;
          stk.push_back({f, 0});
        }
      } else {
        order.push_back(w);
        stk.pop_back();
      }
    }
  }
  return order;
}

// Flexibility masks A(0..2^n-1) for (U, V) via a SAT miter (Fig. 2).
// Only the part of the network that matters is encoded: the fanin cones of
// the POs that V can reach and of the leaves. Copy C' differs from copy C
// only in the transitive fanout of V, so only that part is duplicated.
// Bit-parallel simulation of the original network under random PI
// patterns (copy C). Used only to find witnesses quickly; every fact taken
// from it comes from a real PI assignment, so it never changes the answer.
struct SimData {
  int W = 0;                   // 64-bit words per node
  std::vector<uint64_t> val;   // val[id * W + w]
  const uint64_t* at(int id) const { return &val[(size_t)id * W]; }
};

static void SimulateNetwork(Abc_Ntk_t* ntk,
                            const std::vector<Abc_Obj_t*>& topo, int W,
                            SimData& sim) {
  sim.W = W;
  sim.val.assign((size_t)Abc_NtkObjNumMax(ntk) * W, 0);
  uint64_t seed = 0x9E3779B97F4A7C15ULL;
  for (Abc_Obj_t* w : topo) {
    uint64_t* out = &sim.val[(size_t)Abc_ObjId(w) * W];
    if (Abc_ObjIsCi(w)) {
      for (int i = 0; i < W; ++i) {  // xorshift64
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        out[i] = seed;
      }
    } else if (!Abc_ObjIsNode(w)) {  // constant-1 node
      for (int i = 0; i < W; ++i) out[i] = ~0ULL;
    } else {
      const uint64_t* a = sim.at(Abc_ObjId(Abc_ObjFanin0(w)));
      const uint64_t* b = sim.at(Abc_ObjId(Abc_ObjFanin1(w)));
      uint64_t ca = Abc_ObjFaninC0(w) ? ~0ULL : 0, cb = Abc_ObjFaninC1(w) ? ~0ULL : 0;
      for (int i = 0; i < W; ++i) out[i] = (a[i] ^ ca) & (b[i] ^ cb);
    }
  }
}

static std::vector<unsigned> ComputeFlex(Abc_Ntk_t* ntk,
                                         const std::vector<Abc_Obj_t*>& topo,
                                         const SimData& sim,
                                         const std::vector<int>& V,
                                         const std::vector<int>& U) {
  const int nObj = Abc_NtkObjNumMax(ntk);
  const int n = (int)U.size(), m = (int)V.size();

  std::vector<int> rootIdx(nObj, -1);
  for (int j = 0; j < m; ++j) rootIdx[V[j]] = j;

  // Transitive fanout of V (these nodes differ in copy C').
  std::vector<char> affected(nObj, 0);
  for (Abc_Obj_t* w : topo) {
    int id = Abc_ObjId(w);
    if (rootIdx[id] >= 0) { affected[id] = 1; continue; }
    if (!Abc_ObjIsNode(w)) continue;
    if (affected[Abc_ObjId(Abc_ObjFanin0(w))] ||
        affected[Abc_ObjId(Abc_ObjFanin1(w))])
      affected[id] = 1;
  }

  // Nodes to encode: fanin cones of affected PO drivers and of the leaves.
  std::vector<char> need(nObj, 0);
  {
    std::vector<Abc_Obj_t*> stk;
    Abc_Obj_t* po;
    int i;
    Abc_NtkForEachPo(ntk, po, i)
      if (affected[Abc_ObjId(Abc_ObjFanin0(po))])
        stk.push_back(Abc_ObjFanin0(po));
    for (int u : U) stk.push_back(Abc_NtkObj(ntk, u));
    while (!stk.empty()) {
      Abc_Obj_t* w = stk.back();
      stk.pop_back();
      int id = Abc_ObjId(w);
      if (need[id]) continue;
      need[id] = 1;
      if (Abc_ObjIsNode(w)) {
        stk.push_back(Abc_ObjFanin0(w));
        stk.push_back(Abc_ObjFanin1(w));
      }
    }
  }

  std::vector<int> varC(nObj, -1), varP(nObj, -1);
  int nVars = 0;
  std::vector<std::vector<lit>> clauses;
  auto add = [&](std::initializer_list<lit> c) { clauses.emplace_back(c); };

  // literal of fanin edge k of w in copy C or copy C'
  auto faninLit = [&](Abc_Obj_t* w, int k, bool prime) {
    Abc_Obj_t* f = Abc_ObjFanin(w, k);
    int fc = k == 0 ? Abc_ObjFaninC0(w) : Abc_ObjFaninC1(w);
    int id = Abc_ObjId(f);
    int var = (prime && varP[id] >= 0) ? varP[id] : varC[id];
    return Abc_Var2Lit(var, fc);
  };

  std::vector<int> pVar(m);
  for (int j = 0; j < m; ++j) pVar[j] = nVars++;  // new PIs p_j

  for (Abc_Obj_t* w : topo) {
    int id = Abc_ObjId(w);
    if (!need[id]) continue;
    varC[id] = nVars++;
    if (Abc_ObjIsCi(w)) continue;
    if (!Abc_ObjIsNode(w)) {  // constant-1 node
      add({Abc_Var2Lit(varC[id], 0)});
      continue;
    }
    lit z = Abc_Var2Lit(varC[id], 0);
    lit a = faninLit(w, 0, false), b = faninLit(w, 1, false);
    add({Abc_LitNot(z), a});
    add({Abc_LitNot(z), b});
    add({z, Abc_LitNot(a), Abc_LitNot(b)});

    if (rootIdx[id] >= 0) {  // root: copy C' reads p_j
      varP[id] = pVar[rootIdx[id]];
      continue;
    }
    if (!affected[id]) continue;  // shared between C and C'
    varP[id] = nVars++;
    lit zp = Abc_Var2Lit(varP[id], 0);
    lit ap = faninLit(w, 0, true), bp = faninLit(w, 1, true);
    add({Abc_LitNot(zp), ap});
    add({Abc_LitNot(zp), bp});
    add({zp, Abc_LitNot(ap), Abc_LitNot(bp)});
  }

  // XOR per affected PO pair, OR into mu.
  std::vector<lit> xors;
  Abc_Obj_t* po;
  int i;
  Abc_NtkForEachPo(ntk, po, i) {
    Abc_Obj_t* d = Abc_ObjFanin0(po);
    int did = Abc_ObjId(d);
    if (!affected[did]) continue;  // identical in both copies
    int c = Abc_ObjFaninC0(po);
    lit a = Abc_Var2Lit(varC[did], c), b = Abc_Var2Lit(varP[did], c);
    lit x = Abc_Var2Lit(nVars++, 0);
    add({Abc_LitNot(x), a, b});
    add({Abc_LitNot(x), Abc_LitNot(a), Abc_LitNot(b)});
    add({x, Abc_LitNot(a), b});
    add({x, a, Abc_LitNot(b)});
    xors.push_back(x);
  }
  lit mu = Abc_Var2Lit(nVars++, 0);
  {
    std::vector<lit> big{Abc_LitNot(mu)};
    for (lit x : xors) {
      big.push_back(x);
      add({mu, Abc_LitNot(x)});
    }
    clauses.push_back(big);
  }

  sat_solver* s = sat_solver_new();
  sat_solver_setnvars(s, nVars);
  for (auto& c : clauses)
    sat_solver_addclause(s, c.data(), c.data() + c.size());

  const unsigned nC = 1u << m;
  const unsigned full = (m >= 5) ? 0xFFFFFFFFu : ((1u << nC) - 1u);
  std::vector<unsigned> masks(1u << n, 0);
  std::vector<lit> assume(n + m + 1);
  auto readP = [&]() {  // root value c of the current model of copy C'
    unsigned c = 0;
    for (int j = 0; j < m; ++j)
      c = (c << 1) | (unsigned)(sat_solver_var_value(s, pVar[j]) != 0);
    return c;
  };

  // Simulation: which u are produced by some pattern, and which (u, c)
  // are observed (a PO changes) by some pattern.
  const int W = sim.W;
  const int nPat = W * 64;
  std::vector<char> producedSim(1u << n, 0);
  std::vector<unsigned> badSim(1u << n, 0);  // bit c: c observed under u
  {
    std::vector<int> uOf(nPat, 0);
    for (int t = 0; t < n; ++t) {
      const uint64_t* lv = sim.at(U[t]);
      for (int p = 0; p < nPat; ++p)
        uOf[p] = (uOf[p] << 1) | (int)((lv[p >> 6] >> (p & 63)) & 1u);
    }
    for (int p = 0; p < nPat; ++p) producedSim[uOf[p]] = 1;

    std::vector<Abc_Obj_t*> affList;  // affected, needed, non-root nodes
    std::vector<int> slot(nObj, -1);
    for (Abc_Obj_t* w : topo) {
      int id = Abc_ObjId(w);
      if (need[id] && affected[id] && rootIdx[id] < 0 && Abc_ObjIsNode(w)) {
        slot[id] = (int)affList.size();
        affList.push_back(w);
      }
    }
    std::vector<uint64_t> simP(affList.size() * (size_t)W);
    std::vector<uint64_t> ones(W, ~0ULL), zeros(W, 0);
    std::vector<uint64_t> diff(W);
    for (unsigned c = 0; c < nC; ++c) {
      auto getP = [&](int id) -> const uint64_t* {
        if (rootIdx[id] >= 0)
          return ((c >> (m - 1 - rootIdx[id])) & 1u) ? ones.data()
                                                      : zeros.data();
        if (slot[id] >= 0) return &simP[(size_t)slot[id] * W];
        return sim.at(id);
      };
      for (Abc_Obj_t* w : affList) {
        uint64_t* out = &simP[(size_t)slot[Abc_ObjId(w)] * W];
        const uint64_t* a = getP(Abc_ObjId(Abc_ObjFanin0(w)));
        const uint64_t* b = getP(Abc_ObjId(Abc_ObjFanin1(w)));
        uint64_t ca = Abc_ObjFaninC0(w) ? ~0ULL : 0;
        uint64_t cb = Abc_ObjFaninC1(w) ? ~0ULL : 0;
        for (int i = 0; i < W; ++i) out[i] = (a[i] ^ ca) & (b[i] ^ cb);
      }
      std::fill(diff.begin(), diff.end(), 0);
      Abc_Obj_t* po2;
      int i2;
      Abc_NtkForEachPo(ntk, po2, i2) {
        int did = Abc_ObjId(Abc_ObjFanin0(po2));
        if (!affected[did]) continue;
        const uint64_t* a = sim.at(did);
        const uint64_t* b = getP(did);
        for (int i = 0; i < W; ++i) diff[i] |= a[i] ^ b[i];
      }
      for (int i = 0; i < W; ++i) {
        uint64_t d = diff[i];
        while (d) {
          int bit = __builtin_ctzll(d);
          d &= d - 1;
          badSim[uOf[i * 64 + bit]] |= (1u << c);
        }
      }
    }
  }

  // bad[u] bit c set  <=>  some PI assignment x has U(x) = u and forcing
  // the roots to c changes a PO, i.e. c is NOT in A(u). Start from what
  // simulation already proved, then let SAT find the rest: block every
  // known bad (u, c) pair and ask whether any other pair can still make
  // mu = 1. When the answer is UNSAT, every unblocked pair is allowed
  // (this also covers u that no PI assignment produces).
  std::vector<unsigned> bad(badSim);
  auto blockPair = [&](unsigned u, unsigned c) {
    std::vector<lit> cl;
    for (int t = 0; t < n; ++t)  // U != u
      cl.push_back(Abc_Var2Lit(varC[U[t]], (u >> (n - 1 - t)) & 1u));
    for (int j = 0; j < m; ++j)  // or p != c
      cl.push_back(Abc_Var2Lit(pVar[j], (c >> (m - 1 - j)) & 1u));
    sat_solver_addclause(s, cl.data(), cl.data() + cl.size());
  };
  for (unsigned u = 0; u < (1u << n); ++u)
    for (unsigned c = 0; c < nC; ++c)
      if ((bad[u] >> c) & 1u) blockPair(u, c);

  // Copy C' values of one PI assignment for root value c, using the copy C
  // values of the current SAT model (only affected nodes differ).
  std::vector<Abc_Obj_t*> affOrder;
  for (Abc_Obj_t* w : topo) {
    int id = Abc_ObjId(w);
    if (need[id] && affected[id] && rootIdx[id] < 0 && Abc_ObjIsNode(w))
      affOrder.push_back(w);
  }
  std::vector<char> valC(nObj, 0), valP(nObj, 0);

  while (true) {
    lit muAssume = mu;
    int r = sat_solver_solve(s, &muAssume, &muAssume + 1, 0, 0, 0, 0);
    if (r != l_True) break;  // UNSAT: every unblocked pair is allowed
    // Read x from the model (copy C values) and the leaf value u.
    for (Abc_Obj_t* w : topo) {
      int id = Abc_ObjId(w);
      if (varC[id] >= 0) valC[id] = (char)sat_solver_var_value(s, varC[id]);
    }
    unsigned u = 0;
    for (int t = 0; t < n; ++t) u = (u << 1) | (unsigned)(valC[U[t]] != 0);
    unsigned cModel = readP();
    // For this x, evaluate every root value c and block all observed ones.
    bool blockedAny = false;
    for (unsigned c = 0; c < nC; ++c) {
      if ((bad[u] >> c) & 1u) continue;
      auto getP = [&](int id) -> int {
        if (rootIdx[id] >= 0) return (int)((c >> (m - 1 - rootIdx[id])) & 1u);
        if (affected[id]) return valP[id];
        return valC[id];
      };
      for (Abc_Obj_t* w : affOrder) {
        int id = Abc_ObjId(w);
        int x0 = getP(Abc_ObjId(Abc_ObjFanin0(w))) ^ Abc_ObjFaninC0(w);
        int x1 = getP(Abc_ObjId(Abc_ObjFanin1(w))) ^ Abc_ObjFaninC1(w);
        valP[id] = (char)(x0 & x1);
      }
      bool differs = false;
      Abc_Obj_t* po3;
      int i3;
      Abc_NtkForEachPo(ntk, po3, i3) {
        int did = Abc_ObjId(Abc_ObjFanin0(po3));
        if (affected[did] && getP(did) != valC[did]) { differs = true; break; }
      }
      if (differs) {
        bad[u] |= (1u << c);
        blockPair(u, c);
        blockedAny = true;
      }
    }
    if (!blockedAny) {  // safety net: the model itself is a witness
      bad[u] |= (1u << cModel);
      blockPair(u, cModel);
    }
  }
  for (unsigned u = 0; u < (1u << n); ++u) masks[u] = full & ~bad[u];
  sat_solver_delete(s);
  return masks;
}

}  // namespace

static int Lsv_CommandKLFlex(Abc_Frame_t* frame, int argc, char** argv) {
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    return 1;
  }
  int k = atoi(argv[1]), l = atoi(argv[2]);
  if (k < 1 || l < 1 || k > 16 || l > 5) {
    Abc_Print(-1, "Invalid k or l.\n");
    return 1;
  }
  Abc_Ntk_t* ntk = Abc_FrameReadNtk(frame);
  if (ntk == nullptr) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(ntk)) {
    Abc_Print(-1, "Network must be a strashed AIG. Run strash first.\n");
    return 1;
  }

  KLContext C;
  C.ntk = ntk;
  C.k = k;
  C.l = l;
  const int nObj = Abc_NtkObjNumMax(ntk);
  C.cuts.assign(nObj, CutList());
  C.mV.assign(nObj, 0);
  C.mU.assign(nObj, 0);
  C.mVis.assign(nObj, 0);
  C.mInt.assign(nObj, 0);
  C.mDfs.assign(nObj, 0);

  // Step 1: k-feasible cuts of every node (PA1), then combine.
  std::vector<unsigned char> visited(nObj, 0);
  Abc_Obj_t* node;
  int i;
  Abc_NtkForEachNode(ntk, node, i) {
    BuildCuts(node, k, C.cuts, visited);
    C.andIds.push_back(Abc_ObjId(node));
  }
  std::sort(C.andIds.begin(), C.andIds.end());

  std::vector<KLItem> items;
  for (int r : C.andIds) {
    const CutList& cl = C.cuts[r];
    for (size_t j = 1; j < cl.size(); ++j) {  // skip trivial cut {r}
      KLItem it;
      it.root = r;
      it.leaves = &cl[j].leaves;
      it.cone = ComputeCone(C, Abc_NtkObj(ntk, r), cl[j].leaves);
      items.push_back(std::move(it));
    }
  }
  std::stable_sort(items.begin(), items.end(),
                   [](const KLItem& a, const KLItem& b) {
                     return a.cone.size() > b.cone.size();
                   });

  std::vector<int> V, U, coneUnion;
  EnumerateKL(C, items, 0, V, U, coneUnion);
  if (C.best.empty()) return 0;

  // Step 2: flexibility of each maximum KL cut.
  std::vector<Abc_Obj_t*> topo = TopoOrder(ntk);
  SimData sim;
  SimulateNetwork(ntk, topo, 32, sim);  // 2048 random patterns
  for (const auto& cut : C.best) {
    const std::vector<int>& RV = cut.first;
    const std::vector<int>& RU = cut.second;
    std::vector<unsigned> masks = ComputeFlex(ntk, topo, sim, RV, RU);
    for (size_t t = 0; t < RV.size(); ++t)
      printf(t ? " %d" : "%d", RV[t]);
    printf(":");
    for (int u : RU) printf(" %d", u);
    printf(":");
    for (unsigned msk : masks) printf(" %X", msk);
    printf("\n");
  }
  return 0;
}
