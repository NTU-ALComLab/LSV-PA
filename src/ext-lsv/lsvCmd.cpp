#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include <vector>
#include <map>
#include <set>
#include <unordered_set>
#include <string>
#include <algorithm>
#include <functional>
#include <climits>
#include <cstdint>

#include "sat/cnf/cnf.h"
extern "C" {
    Aig_Man_t* Abc_NtkToDar (Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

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

// ========================== PA1 Functions ==========================

void Lsv_ComputeCuts(Abc_Ntk_t* pNtk, int k, std::vector<std::vector<std::vector<int>>>& nodeCuts) {
  nodeCuts.resize(Abc_NtkObjNumMax(pNtk));
  Abc_Obj_t* pObj;
  int i;

  Abc_NtkForEachPi(pNtk, pObj, i) {
    nodeCuts[Abc_ObjId(pObj)].push_back({(int)Abc_ObjId(pObj)});
  }

  Abc_AigForEachAnd(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    std::vector<std::vector<int>>& cuts = nodeCuts[id];
    cuts.push_back({id});

    Abc_Obj_t* pFanin0 = Abc_ObjFanin0(pObj);
    Abc_Obj_t* pFanin1 = Abc_ObjFanin1(pObj);

    for (const auto& c0 : nodeCuts[Abc_ObjId(pFanin0)]) {
      for (const auto& c1 : nodeCuts[Abc_ObjId(pFanin1)]) {
        std::vector<int> c_union;
        std::set_union(c0.begin(), c0.end(), c1.begin(), c1.end(), std::back_inserter(c_union));
        if (c_union.size() <= (size_t)k) {
          if (std::find(cuts.begin(), cuts.end(), c_union) == cuts.end()) {
            cuts.push_back(c_union);
          }
        }
      }
    }
  }
}

int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (argc != 2) { Abc_Print(-2, "usage: lsv_cut_tt <k>\n"); return 1; }
  if (!pNtk) { Abc_Print(-1, "Empty network.\n"); return 1; }
  if (!Abc_NtkIsStrash(pNtk)) { Abc_Print(-1, "Not AIG.\n"); return 1; }

  int k = atoi(argv[1]);
  if (k < 2 || k > 6) { Abc_Print(-1, "k must be between 2 and 6.\n"); return 1; }

  std::vector<std::vector<std::vector<int>>> nodeCuts;
  Lsv_ComputeCuts(pNtk, k, nodeCuts);

  Abc_Obj_t* pObj;
  int i;
  Abc_AigForEachAnd(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    for (const auto& cut : nodeCuts[id]) {
      printf("%d: ", id);
      for (size_t v = 0; v < cut.size(); ++v) {
        printf("%d%s", cut[v], (v == cut.size() - 1) ? "" : " ");
      }

      std::map<int, uint64_t> memo;
      uint64_t masks[6] = {
        0xAAAAAAAAAAAAAAAAULL,
        0xCCCCCCCCCCCCCCCCULL,
        0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL,
        0xFFFF0000FFFF0000ULL,
        0xFFFFFFFF00000000ULL
      };
      for (size_t v = 0; v < cut.size(); ++v) {
        memo[cut[v]] = masks[cut.size() - 1 - v];
      }

      std::function<uint64_t(Abc_Obj_t*)> eval = [&](Abc_Obj_t* pNode) -> uint64_t {
        int n_id = Abc_ObjId(pNode);
        if (memo.count(n_id)) return memo[n_id];
        if (Abc_AigNodeIsConst(pNode)) return ~(0ULL);
        uint64_t v0 = eval(Abc_ObjFanin0(pNode));
        if (Abc_ObjFaninC0(pNode)) v0 = ~v0;
        uint64_t v1 = eval(Abc_ObjFanin1(pNode));
        if (Abc_ObjFaninC1(pNode)) v1 = ~v1;
        uint64_t res = v0 & v1;
        memo[n_id] = res;
        return res;
      };

      uint64_t tt = eval(pObj);
      if (cut.size() < 6) {
        uint64_t valid_bits_mask = (1ULL << (1ULL << cut.size())) - 1;
        tt &= valid_bits_mask;
      }
      printf(": %llX\n", (unsigned long long)tt);
    }
  }
  return 0;
}

int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (argc != 2) { Abc_Print(-2, "usage: lsv_cut_bddsize <k>\n"); return 1; }
  if (!pNtk) { Abc_Print(-1, "Empty network.\n"); return 1; }
  if (!Abc_NtkIsStrash(pNtk)) { Abc_Print(-1, "Not AIG.\n"); return 1; }

  int k = atoi(argv[1]);
  if (k < 2 || k > 6) { Abc_Print(-1, "k must be between 2 and 6.\n"); return 1; }

  std::vector<std::vector<std::vector<int>>> nodeCuts;
  Lsv_ComputeCuts(pNtk, k, nodeCuts);

  DdManager* dd = Cudd_Init(0, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);

  Abc_Obj_t* pObj;
  int i;
  Abc_AigForEachAnd(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    for (const auto& cut : nodeCuts[id]) {
      printf("%d: ", id);
      for (size_t v = 0; v < cut.size(); ++v) {
        printf("%d%s", cut[v], (v == cut.size() - 1) ? "" : " ");
      }

      std::map<int, DdNode*> memo;
      for (size_t v = 0; v < cut.size(); ++v) {
        DdNode* var = Cudd_bddIthVar(dd, cut[v]);
        Cudd_Ref(var);
        memo[cut[v]] = var;
      }

      std::function<DdNode*(Abc_Obj_t*)> buildBdd = [&](Abc_Obj_t* pNode) -> DdNode* {
        int n_id = Abc_ObjId(pNode);
        if (memo.count(n_id)) return memo[n_id];
        if (Abc_AigNodeIsConst(pNode)) {
          DdNode* res = Cudd_ReadOne(dd);
          Cudd_Ref(res);
          memo[n_id] = res;
          return res;
        }
        DdNode* bdd0 = buildBdd(Abc_ObjFanin0(pNode));
        DdNode* bdd1 = buildBdd(Abc_ObjFanin1(pNode));
        DdNode* bdd0_eff = Abc_ObjFaninC0(pNode) ? Cudd_Not(bdd0) : bdd0;
        DdNode* bdd1_eff = Abc_ObjFaninC1(pNode) ? Cudd_Not(bdd1) : bdd1;
        DdNode* res = Cudd_bddAnd(dd, bdd0_eff, bdd1_eff);
        Cudd_Ref(res);
        memo[n_id] = res;
        return res;
      };

      DdNode* out = buildBdd(pObj);
      int size = Cudd_DagSize(out);
      printf(": %d\n", size);

      for (auto& pair : memo) {
        Cudd_RecursiveDeref(dd, pair.second);
      }
    }
  }

  Cudd_Quit(dd);
  return 0;
}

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

// ========================== PA2 Optimized Implementation ==========================

struct LsvCut {
  int leaves[6];
  int size;
  uint64_t sig;
};

static inline bool lsvCutIsSubset(const LsvCut& a, const LsvCut& b) {
  if (a.size > b.size || (a.sig & b.sig) != a.sig) return false;
  int i = 0, j = 0;
  while (i < a.size && j < b.size) {
    if (a.leaves[i] == b.leaves[j]) { ++i; ++j; }
    else if (a.leaves[i] > b.leaves[j]) { ++j; }
    else return false;
  }
  return i == a.size;
}

static inline bool lsvCutMerge(const LsvCut& a, const LsvCut& b, int k, LsvCut& out) {
  uint64_t sig = a.sig | b.sig;
  if (__builtin_popcountll(sig) > k) return false;
  int i = 0, j = 0, sz = 0;
  while (i < a.size && j < b.size) {
    if (sz >= k) return false;
    if (a.leaves[i] < b.leaves[j]) out.leaves[sz++] = a.leaves[i++];
    else if (a.leaves[i] > b.leaves[j]) out.leaves[sz++] = b.leaves[j++];
    else { out.leaves[sz++] = a.leaves[i++]; ++j; }
  }
  while (i < a.size) {
    if (sz >= k) return false;
    out.leaves[sz++] = a.leaves[i++];
  }
  while (j < b.size) {
    if (sz >= k) return false;
    out.leaves[sz++] = b.leaves[j++];
  }
  out.size = sz;
  out.sig = sig;
  return true;
}

static inline bool lsvVecMergeBound(const std::vector<int>& a, const std::vector<int>& b, int k, std::vector<int>& out) {
  out.clear();
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if ((int)out.size() >= k) return false;
    if (a[i] < b[j]) out.push_back(a[i++]);
    else if (a[i] > b[j]) out.push_back(b[j++]);
    else { out.push_back(a[i++]); ++j; }
  }
  while (i < a.size()) {
    if ((int)out.size() >= k) return false;
    out.push_back(a[i++]);
  }
  while (j < b.size()) {
    if ((int)out.size() >= k) return false;
    out.push_back(b[j++]);
  }
  return true;
}

static inline bool lsvMergeCutIntoVec(const std::vector<int>& a, const LsvCut& b, int k, std::vector<int>& out) {
  out.clear();
  size_t i = 0;
  int j = 0;
  while (i < a.size() && j < b.size) {
    if ((int)out.size() >= k) return false;
    if (a[i] < b.leaves[j]) out.push_back(a[i++]);
    else if (a[i] > b.leaves[j]) out.push_back(b.leaves[j++]);
    else { out.push_back(a[i++]); ++j; }
  }
  while (i < a.size()) {
    if ((int)out.size() >= k) return false;
    out.push_back(a[i++]);
  }
  while (j < b.size) {
    if ((int)out.size() >= k) return false;
    out.push_back(b.leaves[j++]);
  }
  return true;
}

struct VectorPairHash {
  std::size_t operator()(const std::pair<std::vector<int>, std::vector<int>>& p) const {
    std::size_t seed = 0;
    for (int x : p.first) seed ^= std::hash<int>{}(x) + 0x9e3779b9 + (seed << 6) + (seed >> 2);
    seed ^= 0x517cc1b727220a95ULL;
    for (int x : p.second) seed ^= std::hash<int>{}(x) + 0x9e3779b9 + (seed << 6) + (seed >> 2);
    return seed;
  }
};

struct SingleCut {
  int root;
  LsvCut leaves;
  std::vector<int> cone; // R = {root} U interior (sorted)
  int po_esc_count;
  int min_po_esc;
};

struct ConnCut {
  std::vector<int> V;
  std::vector<int> U;
  std::vector<int> R;
  uint64_t u_sig;
  int sz;
};

static inline uint64_t xorshift64(uint64_t& s) {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}

// Compute inclusion-minimal (irredundant) k-feasible cuts for all nodes in topological order
static void Lsv_ComputeMinimalCuts(Abc_Ntk_t* pNtk, int k, std::vector<std::vector<LsvCut>>& minCuts, std::vector<int>& topoAnds) {
  int maxId = Abc_NtkObjNumMax(pNtk);
  minCuts.assign(maxId, {});
  topoAnds.clear();

  // Build topological order over ALL AND nodes (including any not reached by POs)
  std::vector<char> vis(maxId, 0);
  std::function<void(Abc_Obj_t*)> dfsTopo = [&](Abc_Obj_t* pObj) {
    int id = Abc_ObjId(pObj);
    if (vis[id]) return;
    vis[id] = 1;
    if (Abc_ObjIsPi(pObj) || Abc_AigNodeIsConst(pObj)) return;
    if (Abc_ObjFanin0(pObj)) dfsTopo(Abc_ObjFanin0(pObj));
    if (Abc_ObjFanin1(pObj)) dfsTopo(Abc_ObjFanin1(pObj));
    topoAnds.push_back(id);
  };

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    LsvCut c;
    c.leaves[0] = id;
    c.size = 1;
    c.sig = 1ULL << (id & 63);
    minCuts[id].push_back(c);
  }
  {
    LsvCut c0;
    c0.size = 0;
    c0.sig = 0;
    minCuts[0].push_back(c0);
  }
  Abc_AigForEachAnd(pNtk, pObj, i) {
    dfsTopo(pObj);
  }

  for (int id : topoAnds) {
    pObj = Abc_NtkObj(pNtk, id);
    auto& cuts = minCuts[id];
    LsvCut triv;
    triv.leaves[0] = id;
    triv.size = 1;
    triv.sig = 1ULL << (id & 63);
    cuts.push_back(triv);

    int f0 = Abc_ObjId(Abc_ObjFanin0(pObj));
    int f1 = Abc_ObjId(Abc_ObjFanin1(pObj));
    const auto& cuts0 = minCuts[f0];
    const auto& cuts1 = minCuts[f1];

    LsvCut merged;
    for (const auto& c0 : cuts0) {
      for (const auto& c1 : cuts1) {
        if (!lsvCutMerge(c0, c1, k, merged)) continue;
        if (merged.size == 0) continue;

        bool dominated = false;
        for (const auto& ex : cuts) {
          if (lsvCutIsSubset(ex, merged)) {
            dominated = true;
            break;
          }
        }
        if (dominated) continue;

        // Remove any existing cut dominated by merged (never removes triv at index 0)
        size_t writeIdx = 1;
        for (size_t r = 1; r < cuts.size(); ++r) {
          if (!lsvCutIsSubset(merged, cuts[r])) {
            if (writeIdx != r) cuts[writeIdx] = cuts[r];
            ++writeIdx;
          }
        }
        cuts.resize(writeIdx);
        cuts.push_back(merged);
      }
    }
  }
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);

  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    return 1;
  }
  if (!pNtk) { Abc_Print(-1, "Empty network.\n"); return 1; }
  if (!Abc_NtkIsStrash(pNtk)) { Abc_Print(-1, "Not AIG.\n"); return 1; }

  int k = atoi(argv[1]);
  int l = atoi(argv[2]);
  if (k < 2 || k > 6 || l < 1 || l > 4) {
    Abc_Print(-1, "Error: k must be between 2 and 6, and l must be between 1 and 4.\n");
    return 1;
  }

  int maxId = Abc_NtkObjNumMax(pNtk);

  // Precompute whether each node directly drives a PO
  std::vector<char> drivesPo(maxId, 0);
  Abc_Obj_t* pObjTmp;
  int tmpIdx;
  Abc_NtkForEachPo(pNtk, pObjTmp, tmpIdx) {
    Abc_Obj_t* pDrv = Abc_ObjFanin0(pObjTmp);
    if (pDrv) drivesPo[Abc_ObjId(pDrv)] = 1;
  }

  // Step 1.0: Compute inclusion-minimal k-feasible cuts
  std::vector<std::vector<LsvCut>> minCuts;
  std::vector<int> topoAnds;
  Lsv_ComputeMinimalCuts(pNtk, k, minCuts, topoAnds);

  // Reusable timestamp buffers
  std::vector<int> markA(maxId, 0), markB(maxId, 0), markC(maxId, 0), markU(maxId, 0);
  int tsA = 0, tsB = 0, tsC = 0, tsU = 0;
  std::vector<int> qBuf;
  qBuf.reserve(maxId);

  // Check K3 part 2 (each u in U has a path to some PI avoiding U \ {u})
  auto checkK3Only = [&](const std::vector<int>& U) -> bool {
    ++tsU;
    for (int u : U) markU[u] = tsU;
    for (int u : U) {
      ++tsC;
      qBuf.clear();
      markC[u] = tsC;
      qBuf.push_back(u);
      bool ok = false;
      for (size_t h = 0; h < qBuf.size(); ++h) {
        int cur = qBuf[h];
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
        if (Abc_ObjIsPi(pObj)) { ok = true; break; }
        if (Abc_AigNodeIsConst(pObj)) continue;
        Abc_Obj_t* pf0 = Abc_ObjFanin0(pObj);
        if (pf0) {
          int fid = Abc_ObjId(pf0);
          if ((markU[fid] != tsU || fid == u) && markC[fid] != tsC) {
            markC[fid] = tsC;
            qBuf.push_back(fid);
          }
        }
        Abc_Obj_t* pf1 = Abc_ObjFanin1(pObj);
        if (pf1) {
          int fid = Abc_ObjId(pf1);
          if ((markU[fid] != tsU || fid == u) && markC[fid] != tsC) {
            markC[fid] = tsC;
            qBuf.push_back(fid);
          }
        }
      }
      if (!ok) return false;
    }
    return true;
  };

  // Full K1-K4 validator (only called on candidate maximum cuts -> negligible overhead)
  auto validateFullKlCut = [&](const std::vector<int>& U, const std::vector<int>& V, int expectedSz) -> bool {
    if (V.empty() || (int)V.size() > l || (int)U.size() > k) return false;
    ++tsU;
    for (int u : U) markU[u] = tsU;
    for (int v : V) {
      if (markU[v] == tsU) return false; // K1 disjoint
    }

    // K2: downward BFS from V stopping at U
    ++tsA;
    qBuf.clear();
    for (int v : V) {
      markA[v] = tsA;
      qBuf.push_back(v);
    }
    for (size_t h = 0; h < qBuf.size(); ++h) {
      int cur = qBuf[h];
      if (markU[cur] == tsU) continue;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
      if (Abc_ObjIsPi(pObj)) return false; // K2 violation
      if (Abc_AigNodeIsConst(pObj)) continue;
      Abc_Obj_t* pf0 = Abc_ObjFanin0(pObj);
      if (pf0) {
        int fid = Abc_ObjId(pf0);
        if (markA[fid] != tsA) { markA[fid] = tsA; qBuf.push_back(fid); }
      }
      Abc_Obj_t* pf1 = Abc_ObjFanin1(pObj);
      if (pf1) {
        int fid = Abc_ObjId(pf1);
        if (markA[fid] != tsA) { markA[fid] = tsA; qBuf.push_back(fid); }
      }
    }
    for (int u : U) {
      if (markA[u] != tsA) return false; // K3 part 1
    }

    // Exact interior via upward BFS from U within markA
    ++tsB;
    std::vector<int> bq;
    bq.reserve(qBuf.size());
    for (int u : U) {
      markB[u] = tsB;
      bq.push_back(u);
    }
    for (size_t h = 0; h < bq.size(); ++h) {
      int cur = bq[h];
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
      Abc_Obj_t* pFo;
      int fi;
      Abc_ObjForEachFanout(pObj, pFo, fi) {
        if (Abc_ObjIsCo(pFo)) continue;
        int fid = Abc_ObjId(pFo);
        if (markA[fid] == tsA && markB[fid] != tsB) {
          markB[fid] = tsB;
          bq.push_back(fid);
        }
      }
    }

    // Mark V in markC
    ++tsC;
    for (int v : V) markC[v] = tsC;

    // K4: check all interior nodes
    int intCnt = 0;
    for (int id : qBuf) {
      if (markB[id] == tsB && markU[id] != tsU && markC[id] != tsC) {
        ++intCnt;
        if (drivesPo[id]) return false;
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
        Abc_Obj_t* pFo;
        int fi;
        Abc_ObjForEachFanout(pObj, pFo, fi) {
          if (Abc_ObjIsCo(pFo)) return false;
          int fid = Abc_ObjId(pFo);
          bool isRoot = (markC[fid] == tsC);
          bool isInt = (markA[fid] == tsA && markB[fid] == tsB && markU[fid] != tsU);
          if (!isRoot && !isInt) return false;
        }
      }
    }
    if ((int)V.size() + intCnt != expectedSz) return false;
    return checkK3Only(U);
  };

  // Step 1.1: Build SingleCut list and cone_to_cuts inverted index
  std::vector<SingleCut> singleCuts;
  std::vector<std::vector<int>> coneToCuts(maxId);

  for (int v : topoAnds) {
    const auto& cuts = minCuts[v];
    // Skip index 0 (the trivial cut {v})
    for (size_t ci = 1; ci < cuts.size(); ++ci) {
      const LsvCut& c = cuts[ci];
      ++tsA;
      ++tsU;
      for (int j = 0; j < c.size; ++j) markU[c.leaves[j]] = tsU;

      // Downward BFS from v stopping at c.leaves
      qBuf.clear();
      markA[v] = tsA;
      qBuf.push_back(v);
      bool k2Ok = true;
      for (size_t h = 0; h < qBuf.size(); ++h) {
        int cur = qBuf[h];
        if (markU[cur] == tsU) continue;
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
        if (Abc_ObjIsPi(pObj)) { k2Ok = false; break; }
        if (Abc_AigNodeIsConst(pObj)) continue;
        Abc_Obj_t* pf0 = Abc_ObjFanin0(pObj);
        if (pf0) {
          int fid = Abc_ObjId(pf0);
          if (markA[fid] != tsA) { markA[fid] = tsA; qBuf.push_back(fid); }
        }
        Abc_Obj_t* pf1 = Abc_ObjFanin1(pObj);
        if (pf1) {
          int fid = Abc_ObjId(pf1);
          if (markA[fid] != tsA) { markA[fid] = tsA; qBuf.push_back(fid); }
        }
      }
      if (!k2Ok) continue;

      bool allReached = true;
      for (int j = 0; j < c.size; ++j) {
        if (markA[c.leaves[j]] != tsA) { allReached = false; break; }
      }
      if (!allReached) continue;

      // Upward BFS from c.leaves within markA to get exact nodes on paths from v to leaves
      ++tsB;
      std::vector<int> bq;
      bq.reserve(qBuf.size());
      for (int j = 0; j < c.size; ++j) {
        markB[c.leaves[j]] = tsB;
        bq.push_back(c.leaves[j]);
      }
      for (size_t h = 0; h < bq.size(); ++h) {
        int cur = bq[h];
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
        Abc_Obj_t* pFo;
        int fi;
        Abc_ObjForEachFanout(pObj, pFo, fi) {
          if (Abc_ObjIsCo(pFo)) continue;
          int fid = Abc_ObjId(pFo);
          if (markA[fid] == tsA && markB[fid] != tsB) {
            markB[fid] = tsB;
            bq.push_back(fid);
          }
        }
      }

      SingleCut sc;
      sc.root = v;
      sc.leaves = c;
      sc.po_esc_count = 0;
      sc.min_po_esc = INT_MAX;

      sc.cone.push_back(v);
      for (int id : qBuf) {
        if (id != v && markU[id] != tsU && markB[id] == tsB) {
          sc.cone.push_back(id);
          if (drivesPo[id]) {
            sc.po_esc_count++;
            if (id < sc.min_po_esc) sc.min_po_esc = id;
          }
        }
      }
      // If more than l-1 interior nodes drive POs, can never satisfy K4 with <= l roots
      if (sc.po_esc_count >= l) continue;

      std::sort(sc.cone.begin(), sc.cone.end());
      int scIdx = (int)singleCuts.size();
      for (int w : sc.cone) {
        coneToCuts[w].push_back(scIdx);
      }
      singleCuts.push_back(std::move(sc));
    }
  }

  // Step 1.2 (Phase 1A): Enumerate all valid CONE-CONNECTED KL cuts using K4-guided branching
  std::vector<ConnCut> connCuts;
  std::unordered_set<std::pair<std::vector<int>, std::vector<int>>, VectorPairHash> visitedStates;
  std::unordered_set<std::pair<std::vector<int>, std::vector<int>>, VectorPairHash> recordedConn;

  // Helper to merge two sorted vectors
  auto mergeSorted = [](const std::vector<int>& a, const std::vector<int>& b, std::vector<int>& out) {
    out.clear();
    out.reserve(a.size() + b.size());
    std::set_union(a.begin(), a.end(), b.begin(), b.end(), std::back_inserter(out));
  };

  std::function<void(int, const std::vector<int>&, const std::vector<int>&, const std::vector<int>&)> dfsConn =
      [&](int minV, const std::vector<int>& currV, const std::vector<int>& currU, const std::vector<int>& currR) {
    // Deduplicate DFS state (sorted V, sorted U)
    if (!visitedStates.insert({currV, currU}).second) return;

    // Mark currV and currR for O(1) K4 inspection
    ++tsA; // markA = currR
    ++tsB; // markB = currV
    for (int r : currR) markA[r] = tsA;
    for (int v : currV) markB[v] = tsB;

    // Inspect interior nodes (currR \ currV) for K4 violations
    int poViolNode = -1;
    int bestViolW = -1;
    int bestViolF = -1;
    size_t bestBranch = SIZE_MAX;

    for (int w : currR) {
      if (markB[w] == tsB) continue; // w is a root
      if (drivesPo[w]) {
        poViolNode = w;
        break; // Highest priority forced move
      }
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, w);
      Abc_Obj_t* pFo;
      int fi;
      Abc_ObjForEachFanout(pObj, pFo, fi) {
        if (Abc_ObjIsCo(pFo)) {
          poViolNode = w;
          break;
        }
        int fid = Abc_ObjId(pFo);
        if (markA[fid] != tsA) {
          size_t bsz = coneToCuts[fid].size();
          if (bsz < bestBranch) {
            bestBranch = bsz;
            bestViolW = w;
            bestViolF = fid;
          }
        }
      }
      if (poViolNode != -1) break;
    }

    auto tryAddInteriorAsRoot = [&](int w) {
      if (w <= minV || (int)currV.size() >= l) return;
      std::vector<int> nextV = currV;
      nextV.insert(std::lower_bound(nextV.begin(), nextV.end(), w), w);
      dfsConn(minV, nextV, currU, currR);
    };

    auto tryAddSingleCut = [&](int scIdx) {
      if ((int)currV.size() >= l) return;
      const SingleCut& sc = singleCuts[scIdx];
      if (sc.root <= minV) return;
      if (std::binary_search(currV.begin(), currV.end(), sc.root)) return;
      if (std::binary_search(currU.begin(), currU.end(), sc.root)) return;

      // Exactness pruning: sc.leaves must be disjoint from currR, and currU disjoint from sc.cone
      for (int j = 0; j < sc.leaves.size; ++j) {
        if (std::binary_search(currR.begin(), currR.end(), sc.leaves.leaves[j])) return;
      }
      for (int u : currU) {
        if (std::binary_search(sc.cone.begin(), sc.cone.end(), u)) return;
      }

      std::vector<int> nextU;
      nextU.reserve(k);
      if (!lsvMergeCutIntoVec(currU, sc.leaves, k, nextU)) return;

      std::vector<int> nextV = currV;
      nextV.insert(std::lower_bound(nextV.begin(), nextV.end(), sc.root), sc.root);

      std::vector<int> nextR;
      mergeSorted(currR, sc.cone, nextR);
      dfsConn(minV, nextV, nextU, nextR);
    };

    // Case 1: Interior node drives a PO -> MUST add poViolNode to V
    if (poViolNode != -1) {
      tryAddInteriorAsRoot(poViolNode);
      return;
    }

    // Case 2: K4 violated at interior node bestViolW with external fanout bestViolF
    if (bestViolW != -1) {
      if ((int)currV.size() >= l) return;
      // Option 1: Make bestViolW a root
      tryAddInteriorAsRoot(bestViolW);
      // Option 2: Absorb bestViolF via some cut whose cone contains bestViolF
      for (int scIdx : coneToCuts[bestViolF]) {
        tryAddSingleCut(scIdx);
      }
      return;
    }

    // Case 3: K4 satisfied! Check K3 and record as valid cone-connected KL cut
    if (checkK3Only(currU)) {
      if (recordedConn.insert({currV, currU}).second) {
        ConnCut cc;
        cc.V = currV;
        cc.U = currU;
        cc.R = currR;
        cc.sz = (int)currR.size();
        cc.u_sig = 0;
        for (int u : currU) cc.u_sig |= (1ULL << (u & 63));
        connCuts.push_back(std::move(cc));
      }
    }

    // Can still expand to larger cone-connected cuts if |V| < l
    if ((int)currV.size() >= l) return;

    // Option A: Promote an interior node w > minV to a root (same U and R)
    for (int w : currR) {
      if (w > minV && !std::binary_search(currV.begin(), currV.end(), w)) {
        tryAddInteriorAsRoot(w);
      }
    }

    // Option B: Add a SingleCut overlapping currR with root not in currR
    std::vector<int> candCuts;
    for (int x : currR) {
      for (int scIdx : coneToCuts[x]) {
        const SingleCut& sc = singleCuts[scIdx];
        if (sc.root > minV && !std::binary_search(currR.begin(), currR.end(), sc.root)) {
          candCuts.push_back(scIdx);
        }
      }
    }
    std::sort(candCuts.begin(), candCuts.end());
    candCuts.erase(std::unique(candCuts.begin(), candCuts.end()), candCuts.end());
    for (int scIdx : candCuts) {
      tryAddSingleCut(scIdx);
    }
  };

  for (size_t si = 0; si < singleCuts.size(); ++si) {
    const SingleCut& sc = singleCuts[si];
    // If a mandatory PO-driving interior node has ID < sc.root, this component's true min_v < sc.root
    if (sc.min_po_esc < sc.root) continue;
    std::vector<int> initV = {sc.root};
    std::vector<int> initU(sc.leaves.leaves, sc.leaves.leaves + sc.leaves.size);
    dfsConn(sc.root, initV, initU, sc.cone);
  }

  if (connCuts.empty()) return 0;

  // Step 1.3 (Phase 1B): Combine pairwise-cone-disjoint ConnCuts using exact Branch-and-Bound
  std::vector<std::vector<int>> buckets(l + 1);
  for (int idx = 0; idx < (int)connCuts.size(); ++idx) {
    buckets[connCuts[idx].V.size()].push_back(idx);
  }
  for (int lv = 1; lv <= l; ++lv) {
    std::sort(buckets[lv].begin(), buckets[lv].end(), [&](int a, int b) {
      return connCuts[a].sz > connCuts[b].sz;
    });
  }

  // Generate all non-decreasing tuples of bucket sizes with sum <= l
  std::vector<std::vector<int>> tuples;
  std::vector<int> curTup;
  std::function<void(int, int)> genTuples = [&](int minLv, int remL) {
    if (!curTup.empty()) tuples.push_back(curTup);
    for (int lv = minLv; lv <= remL; ++lv) {
      if (buckets[lv].empty()) continue;
      curTup.push_back(lv);
      genTuples(lv, remL - lv);
      curTup.pop_back();
    }
  };
  genTuples(1, l);

  // Sort tuples descending by theoretical maximum size so max_size tightens immediately
  auto tupleUpperBound = [&](const std::vector<int>& tup) -> int {
    int sum = 0;
    for (int lv : tup) sum += connCuts[buckets[lv][0]].sz;
    return sum;
  };
  std::sort(tuples.begin(), tuples.end(), [&](const std::vector<int>& a, const std::vector<int>& b) {
    return tupleUpperBound(a) > tupleUpperBound(b);
  });

  int max_size = -1;
  std::set<std::pair<std::vector<int>, std::vector<int>>> best_kl_cuts;

  // Track used nodes in R_curr and U_curr via timestamp counts for O(|R|+|U|) disjointness
  std::vector<int> inR(maxId, 0), inUCount(maxId, 0);
  int combRun = 0;

  for (const auto& tup : tuples) {
    int ub0 = tupleUpperBound(tup);
    if (ub0 < max_size) break; // All remaining tuples have even smaller upper bound

    int tLen = (int)tup.size();
    std::vector<int> sufMax(tLen + 1, 0);
    for (int t = tLen - 1; t >= 0; --t) {
      sufMax[t] = sufMax[t + 1] + connCuts[buckets[tup[t]][0]].sz;
    }

    ++combRun;
    std::vector<int> chosenIdxs;
    chosenIdxs.reserve(tLen);

    std::function<void(int, int, int, const std::vector<int>&, uint64_t)> searchTuple =
        [&](int t, int startPos, int currSz, const std::vector<int>& currU, uint64_t currUSig) {
      if (t == tLen) {
        if (currSz < max_size) return;
        if (tLen > 1 && !checkK3Only(currU)) return;

        std::vector<int> fullV;
        fullV.reserve(l);
        for (int cIdx : chosenIdxs) {
          for (int v : connCuts[cIdx].V) fullV.push_back(v);
        }
        std::sort(fullV.begin(), fullV.end());

        // Final K1-K4 safety check on candidate maximum cuts
        if (!validateFullKlCut(currU, fullV, currSz)) return;

        if (currSz > max_size) {
          max_size = currSz;
          best_kl_cuts.clear();
          best_kl_cuts.insert({fullV, currU});
        } else if (currSz == max_size) {
          best_kl_cuts.insert({fullV, currU});
        }
        return;
      }

      const auto& bkt = buckets[tup[t]];
      int remMax = sufMax[t + 1];
      int nextStartBase = (t + 1 < tLen && tup[t + 1] == tup[t]) ? 1 : 0;

      for (int pos = startPos; pos < (int)bkt.size(); ++pos) {
        const ConnCut& cc = connCuts[bkt[pos]];
        // Exact sorted Branch-and-Bound cutoff
        if (currSz + cc.sz + remMax < max_size) break;

        // Fast bitmask lower bound on leaf union size
        uint64_t nextUSig = currUSig | cc.u_sig;
        if (__builtin_popcountll(nextUSig) > k) continue;

        // Check cone disjointness: cc.R disjoint from R_curr and U_curr; cc.U disjoint from R_curr
        bool ok = true;
        if (t > 0) {
          for (int r : cc.R) {
            if (inR[r] == combRun || inUCount[r] > 0) { ok = false; break; }
          }
          if (ok) {
            for (int u : cc.U) {
              if (inR[u] == combRun) { ok = false; break; }
            }
          }
        }
        if (!ok) continue;

        std::vector<int> nextU;
        nextU.reserve(k);
        if (!lsvVecMergeBound(currU, cc.U, k, nextU)) continue;

        // Mark cc.R and cc.U
        for (int r : cc.R) inR[r] = combRun;
        for (int u : cc.U) inUCount[u]++;
        chosenIdxs.push_back(bkt[pos]);

        searchTuple(t + 1, nextStartBase ? (pos + 1) : 0, currSz + cc.sz, nextU, nextUSig);

        chosenIdxs.pop_back();
        for (int u : cc.U) inUCount[u]--;
        for (int r : cc.R) inR[r] = 0;
      }
    };

    std::vector<int> emptyU;
    searchTuple(0, 0, 0, emptyU, 0ULL);
  }

  if (best_kl_cuts.empty()) return 0;

  // ========================== Phase 2: Cone-Extracted Miter + Simulation + Smart SAT ==========================

  std::map<std::vector<int>, std::vector<std::vector<int>>> cuts_by_v;
  for (const auto& cut : best_kl_cuts) {
    cuts_by_v[cut.first].push_back(cut.second);
  }

  std::vector<int> inTfo(maxId, 0), inRel(maxId, 0), inVMark(maxId, 0);
  int tfoTs = 0, relTs = 0, vTs = 0;

  std::vector<uint64_t> simC(maxId, 0), simCp(maxId, 0);
  std::vector<uint64_t> ttMemo(maxId, 0);
  std::vector<int> ttVis(maxId, 0);
  int ttTs = 0;

  const uint64_t ttMasks[6] = {
    0xAAAAAAAAAAAAAAAAULL,
    0xCCCCCCCCCCCCCCCCULL,
    0xF0F0F0F0F0F0F0F0ULL,
    0xFF00FF00FF00FF00ULL,
    0xFFFF0000FFFF0000ULL,
    0xFFFFFFFF00000000ULL
  };

  bool hasError = false;

  for (auto& v_group : cuts_by_v) {
    const std::vector<int>& V = v_group.first;
    auto& U_list = v_group.second;
    int m = (int)V.size();
    uint64_t fullMask = (1ULL << (1ULL << m)) - 1;

    // 1. Find TFO(V) and AffectedPOs
    ++tfoTs;
    ++vTs;
    qBuf.clear();
    for (int v : V) {
      inTfo[v] = tfoTs;
      inVMark[v] = vTs;
      qBuf.push_back(v);
    }
    std::vector<Abc_Obj_t*> affectedPos;
    for (size_t h = 0; h < qBuf.size(); ++h) {
      int cur = qBuf[h];
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, cur);
      Abc_Obj_t* pFo;
      int fi;
      Abc_ObjForEachFanout(pObj, pFo, fi) {
        if (Abc_ObjIsCo(pFo)) {
          if (inTfo[Abc_ObjId(pFo)] != tfoTs) {
            inTfo[Abc_ObjId(pFo)] = tfoTs;
            affectedPos.push_back(pFo);
          }
        } else {
          int fid = Abc_ObjId(pFo);
          if (inTfo[fid] != tfoTs) {
            inTfo[fid] = tfoTs;
            qBuf.push_back(fid);
          }
        }
      }
    }

    // Fast path: if V cannot reach any PO, every (u, c) is allowed
    if (affectedPos.empty()) {
      for (const auto& U : U_list) {
        int n = (int)U.size();
        for (int vi = 0; vi < m; ++vi) printf("%d%s", V[vi], vi == m - 1 ? "" : " ");
        printf(": ");
        for (int ui = 0; ui < n; ++ui) printf("%d%s", U[ui], ui == n - 1 ? "" : " ");
        printf(": ");
        for (int u_val = 0; u_val < (1 << n); ++u_val) {
          printf("%llX%s", (unsigned long long)fullMask, u_val == (1 << n) - 1 ? "" : " ");
        }
        printf("\n");
      }
      continue;
    }

    // 2. Collect union of all U in this V-group
    std::set<int> all_U_set;
    for (const auto& U : U_list) {
      for (int u : U) all_U_set.insert(u);
    }
    std::vector<int> all_U(all_U_set.begin(), all_U_set.end());

    // 3. Extract ONLY the relevant cone: TFI(affectedPos) U TFI(all_U) in topological order
    ++relTs;
    std::vector<int> relPis, relAnds, tfoRelAnds;
    std::function<void(Abc_Obj_t*)> collectRel = [&](Abc_Obj_t* pObj) {
      int id = Abc_ObjId(pObj);
      if (inRel[id] == relTs) return;
      inRel[id] = relTs;
      if (Abc_AigNodeIsConst(pObj)) return;
      if (Abc_ObjIsPi(pObj)) {
        relPis.push_back(id);
        return;
      }
      collectRel(Abc_ObjFanin0(pObj));
      collectRel(Abc_ObjFanin1(pObj));
      relAnds.push_back(id);
      if (inTfo[id] == tfoTs && inVMark[id] != vTs) {
        tfoRelAnds.push_back(id);
      }
    };

    for (Abc_Obj_t* pPo : affectedPos) {
      collectRel(Abc_ObjFanin0(pPo));
    }
    for (int u : all_U) {
      collectRel(Abc_NtkObj(pNtk, u));
    }

    // 4. Bit-parallel random simulation on the relevant cone to pre-eliminate disallowed (u, c)
    const int SIM_WORDS = 16; // 1024 patterns
    const int nC = 1 << m;
    std::vector<std::vector<uint64_t>> simDiff(SIM_WORDS, std::vector<uint64_t>(nC, 0ULL));
    std::vector<std::vector<uint64_t>> simUVal(SIM_WORDS, std::vector<uint64_t>(all_U.size(), 0ULL));
    uint64_t rngState = 0x9e3779b97f4a7c15ULL ^ (uint64_t)V[0];

    simC[0] = ~0ULL;
    simCp[0] = ~0ULL;

    for (int w = 0; w < SIM_WORDS; ++w) {
      for (int pid : relPis) {
        uint64_t r = xorshift64(rngState);
        simC[pid] = r;
        simCp[pid] = r;
      }
      for (int id : relAnds) {
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
        uint64_t v0 = simC[Abc_ObjId(Abc_ObjFanin0(pObj))];
        if (Abc_ObjFaninC0(pObj)) v0 = ~v0;
        uint64_t v1 = simC[Abc_ObjId(Abc_ObjFanin1(pObj))];
        if (Abc_ObjFaninC1(pObj)) v1 = ~v1;
        uint64_t res = v0 & v1;
        simC[id] = res;
        simCp[id] = res;
      }
      for (size_t ui = 0; ui < all_U.size(); ++ui) {
        simUVal[w][ui] = simC[all_U[ui]];
      }
      for (int c_val = 0; c_val < nC; ++c_val) {
        for (int j = 0; j < m; ++j) {
          bool bit = ((c_val >> (m - 1 - j)) & 1) != 0;
          simCp[V[j]] = bit ? ~0ULL : 0ULL;
        }
        for (int id : tfoRelAnds) {
          Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
          uint64_t v0 = simCp[Abc_ObjId(Abc_ObjFanin0(pObj))];
          if (Abc_ObjFaninC0(pObj)) v0 = ~v0;
          uint64_t v1 = simCp[Abc_ObjId(Abc_ObjFanin1(pObj))];
          if (Abc_ObjFaninC1(pObj)) v1 = ~v1;
          simCp[id] = v0 & v1;
        }
        uint64_t diff = 0;
        for (Abc_Obj_t* pPo : affectedPos) {
          int did = Abc_ObjId(Abc_ObjFanin0(pPo));
          diff |= (simC[did] ^ simCp[did]);
        }
        simDiff[w][c_val] = diff;
      }
    }

    // 5. Build Cone-Extracted Miter Network
    Abc_Ntk_t* pMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    std::vector<Abc_Obj_t*> mapC(maxId, nullptr), mapCp(maxId, nullptr);

    mapC[0] = Abc_AigConst1(pMiter);
    mapCp[0] = Abc_AigConst1(pMiter);

    for (int pid : relPis) {
      Abc_Obj_t* pPi = Abc_NtkCreatePi(pMiter);
      mapC[pid] = pPi;
      mapCp[pid] = pPi;
    }
    int nRelPis = (int)relPis.size();

    std::vector<Abc_Obj_t*> p_PIs(m, nullptr);
    for (int j = 0; j < m; ++j) {
      p_PIs[j] = Abc_NtkCreatePi(pMiter);
    }

    for (int id : relAnds) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
      Abc_Obj_t* pF0 = Abc_ObjFanin0(pObj);
      Abc_Obj_t* pF1 = Abc_ObjFanin1(pObj);
      int id0 = Abc_AigNodeIsConst(pF0) ? 0 : Abc_ObjId(pF0);
      int id1 = Abc_AigNodeIsConst(pF1) ? 0 : Abc_ObjId(pF1);

      Abc_Obj_t* f0 = Abc_ObjNotCond(mapC[id0], Abc_ObjFaninC0(pObj));
      Abc_Obj_t* f1 = Abc_ObjNotCond(mapC[id1], Abc_ObjFaninC1(pObj));
      mapC[id] = Abc_AigAnd((Abc_Aig_t*)pMiter->pManFunc, f0, f1);

      if (inVMark[id] == vTs) {
        int vPos = (int)(std::lower_bound(V.begin(), V.end(), id) - V.begin());
        mapCp[id] = p_PIs[vPos];
      } else if (inTfo[id] != tfoTs) {
        mapCp[id] = mapC[id]; // Directly share logic outside TFO(V)
      } else {
        Abc_Obj_t* f0p = Abc_ObjNotCond(mapCp[id0], Abc_ObjFaninC0(pObj));
        Abc_Obj_t* f1p = Abc_ObjNotCond(mapCp[id1], Abc_ObjFaninC1(pObj));
        mapCp[id] = Abc_AigAnd((Abc_Aig_t*)pMiter->pManFunc, f0p, f1p);
      }
    }

    // Build mu = OR of XORs of AffectedPOs
    Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(pMiter));
    for (Abc_Obj_t* pPo : affectedPos) {
      Abc_Obj_t* pDrv = Abc_ObjFanin0(pPo);
      int did = Abc_AigNodeIsConst(pDrv) ? 0 : Abc_ObjId(pDrv);
      bool c = Abc_ObjFaninC0(pPo);
      Abc_Obj_t* cDrv = Abc_ObjNotCond(mapC[did], c);
      Abc_Obj_t* cpDrv = Abc_ObjNotCond(mapCp[did], c);
      Abc_Obj_t* pXor = Abc_AigXor((Abc_Aig_t*)pMiter->pManFunc, cDrv, cpDrv);
      pMu = Abc_AigOr((Abc_Aig_t*)pMiter->pManFunc, pMu, pXor);
    }
    Abc_Obj_t* poMu = Abc_NtkCreatePo(pMiter);
    Abc_ObjAddFanin(poMu, pMu);

    std::map<int, int> u_to_all_idx;
    for (size_t ui = 0; ui < all_U.size(); ++ui) {
      int u = all_U[ui];
      Abc_Obj_t* po = Abc_NtkCreatePo(pMiter);
      Abc_Obj_t* mappedU = mapC[u] ? mapC[u] : Abc_AigConst1(pMiter);
      Abc_ObjAddFanin(po, mappedU);
      u_to_all_idx[u] = (int)ui;
    }

    Abc_AigCleanup((Abc_Aig_t*)pMiter->pManFunc);

    Aig_Man_t* pDar = Abc_NtkToDar(pMiter, 0, 0);
    if (!pDar) {
      Abc_Print(-1, "Failed to convert miter to AIG.\n");
      Abc_NtkDelete(pMiter);
      hasError = true;
      continue;
    }
    Cnf_Dat_t* pCnf = Cnf_Derive(pDar, Abc_NtkPoNum(pMiter));
    if (!pCnf) {
      Abc_Print(-1, "Failed to derive CNF.\n");
      Aig_ManStop(pDar);
      Abc_NtkDelete(pMiter);
      hasError = true;
      continue;
    }
    sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
    if (!pSat) {
      Abc_Print(-1, "Failed to initialize SAT solver for V-group. Aborting.\n");
      Cnf_DataFree(pCnf);
      Aig_ManStop(pDar);
      Abc_NtkDelete(pMiter);
      hasError = true;
      continue;
    }

    std::vector<int> v_vars(m, -1);
    bool invalid_v = false;
    for (int j = 0; j < m; ++j) {
      Aig_Obj_t* pAigPi = Aig_ManCi(pDar, nRelPis + j);
      v_vars[j] = pCnf->pVarNums[pAigPi->Id];
      if (v_vars[j] < 0) invalid_v = true;
    }
    Aig_Obj_t* pMuPo = Aig_ManCo(pDar, 0);
    int mu_var = pCnf->pVarNums[pMuPo->Id];
    if (mu_var < 0) invalid_v = true;

    if (invalid_v) {
      Abc_Print(-1, "Error: Invalid SAT variable for V or Mu. Aborting V-group.\n");
      sat_solver_delete(pSat);
      Cnf_DataFree(pCnf);
      Aig_ManStop(pDar);
      Abc_NtkDelete(pMiter);
      hasError = true;
      continue;
    }

    // 6. Solve Flexibility for each U in this V-group
    for (const auto& U : U_list) {
      int n = (int)U.size();
      int nU = 1 << n;

      std::vector<int> u_vars(n, -1);
      std::vector<int> u_all_idxs(n, 0);
      bool invalid_u = false;
      for (int j = 0; j < n; ++j) {
        int aIdx = u_to_all_idx[U[j]];
        u_all_idxs[j] = aIdx;
        Aig_Obj_t* pAigPo = Aig_ManCo(pDar, aIdx + 1);
        u_vars[j] = pCnf->pVarNums[pAigPo->Id];
        if (u_vars[j] < 0) invalid_u = true;
      }
      if (invalid_u) {
        Abc_Print(-1, "Error: Invalid SAT variable for U output. Aborting cut.\n");
        hasError = true;
        continue;
      }

      // Compute exact original root truth tables V(U) in O(|R|) to skip c_orig in SAT
      ++ttTs;
      for (int j = 0; j < n; ++j) {
        ttVis[U[j]] = ttTs;
        ttMemo[U[j]] = ttMasks[n - 1 - j];
      }
      std::function<uint64_t(Abc_Obj_t*)> evalCutTt = [&](Abc_Obj_t* pNode) -> uint64_t {
        int nid = Abc_ObjId(pNode);
        if (ttVis[nid] == ttTs) return ttMemo[nid];
        if (Abc_AigNodeIsConst(pNode)) return ~0ULL;
        uint64_t v0 = evalCutTt(Abc_ObjFanin0(pNode));
        if (Abc_ObjFaninC0(pNode)) v0 = ~v0;
        uint64_t v1 = evalCutTt(Abc_ObjFanin1(pNode));
        if (Abc_ObjFaninC1(pNode)) v1 = ~v1;
        uint64_t res = v0 & v1;
        ttVis[nid] = ttTs;
        ttMemo[nid] = res;
        return res;
      };
      std::vector<uint64_t> rootTt(m, 0ULL);
      for (int r = 0; r < m; ++r) {
        rootTt[r] = evalCutTt(Abc_NtkObj(pNtk, V[r]));
      }

      // Aggregate simulation counterexamples for this U
      uint64_t simDisallowed[64] = {0};
      for (int w = 0; w < SIM_WORDS; ++w) {
        uint64_t anyDiff = 0;
        for (int c_val = 0; c_val < nC; ++c_val) anyDiff |= simDiff[w][c_val];
        if (!anyDiff) continue;

        int laneU[64];
        uint64_t tmpAny = anyDiff;
        while (tmpAny) {
          int b = __builtin_ctzll(tmpAny);
          tmpAny &= tmpAny - 1;
          int u_val = 0;
          for (int j = 0; j < n; ++j) {
            u_val = (u_val << 1) | (int)((simUVal[w][u_all_idxs[j]] >> b) & 1ULL);
          }
          laneU[b] = u_val;
        }
        for (int c_val = 0; c_val < nC; ++c_val) {
          uint64_t d = simDiff[w][c_val];
          while (d) {
            int b = __builtin_ctzll(d);
            d &= d - 1;
            simDisallowed[laneU[b]] |= (1ULL << c_val);
          }
        }
      }

      bool invalid_sat_status = false;
      std::vector<uint64_t> masks(nU, 0ULL);
      std::vector<lit> Lits;
      Lits.reserve(n + m + 1);

      for (int u_val = 0; u_val < nU; ++u_val) {
        Lits.clear();
        for (int j = 0; j < n; ++j) {
          bool bit = ((u_val >> (n - 1 - j)) & 1) != 0;
          Lits.push_back(toLitCond(u_vars[j], !bit));
        }
        Lits.push_back(toLitCond(mu_var, 0)); // Assert mu = 1

        int c_orig = 0;
        for (int r = 0; r < m; ++r) {
          c_orig = (c_orig << 1) | (int)((rootTt[r] >> u_val) & 1ULL);
        }

        uint64_t disallowed = simDisallowed[u_val];
        uint64_t allowed = (1ULL << c_orig);

        // If simulation hasn't proved any disallowed c, do ONE combined query [U=u, mu=1]
        if (disallowed == 0) {
          int stAll = sat_solver_solve(pSat, Lits.data(), Lits.data() + Lits.size(), 0, 0, 0, 0);
          if (stAll == l_False) {
            // Either U=u is unreachable (SDC) or no c can change any PO (full ODC)
            masks[u_val] = fullMask;
            continue;
          } else if (stAll == l_True) {
            // Harvest one disallowed c directly from the SAT model
            int c_found = 0;
            for (int j = 0; j < m; ++j) {
              c_found = (c_found << 1) | sat_solver_var_value(pSat, v_vars[j]);
            }
            disallowed |= (1ULL << c_found);
          } else {
            Abc_Print(-1, "Error: SAT solver returned l_Undef on [U=u, mu=1]. Aborting cut.\n");
            invalid_sat_status = true;
            break;
          }
        }

        // Only query SAT for remaining undecided c_val
        uint64_t decided = allowed | disallowed;
        for (int c_val = 0; c_val < nC; ++c_val) {
          if ((decided >> c_val) & 1ULL) continue;

          size_t baseSize = Lits.size();
          for (int j = 0; j < m; ++j) {
            bool bit = ((c_val >> (m - 1 - j)) & 1) != 0;
            Lits.push_back(toLitCond(v_vars[j], !bit));
          }

          int st = sat_solver_solve(pSat, Lits.data(), Lits.data() + Lits.size(), 0, 0, 0, 0);
          Lits.resize(baseSize);

          if (st == l_False) {
            allowed |= (1ULL << c_val);
          } else if (st == l_Undef) {
            Abc_Print(-1, "Error: SAT solver returned l_Undef during flexibility check. Aborting cut.\n");
            invalid_sat_status = true;
            break;
          }
        }
        if (invalid_sat_status) break;
        masks[u_val] = allowed;
      }

      if (invalid_sat_status) {
        hasError = true;
      } else {
        for (int vi = 0; vi < m; ++vi) printf("%d%s", V[vi], vi == m - 1 ? "" : " ");
        printf(": ");
        for (int ui = 0; ui < n; ++ui) printf("%d%s", U[ui], ui == n - 1 ? "" : " ");
        printf(": ");
        for (int u_val = 0; u_val < nU; ++u_val) {
          printf("%llX%s", (unsigned long long)masks[u_val], u_val == nU - 1 ? "" : " ");
        }
        printf("\n");
      }
    }

    sat_solver_delete(pSat);
    Cnf_DataFree(pCnf);
    Aig_ManStop(pDar);
    Abc_NtkDelete(pMiter);
  }

  return hasError ? 1 : 0;
}