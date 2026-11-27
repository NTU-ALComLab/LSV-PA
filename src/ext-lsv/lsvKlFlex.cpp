#include "aig/gia/gia.h"
#include "aig/gia/giaAig.h"
#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "proof/cec/cec.h"
#include "sat/cadical/cadicalSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_set>
#include <vector>

namespace {

// ============================================================
// Data Structures & Compact Utilities
// ============================================================

struct Cut {
  uint64_t sig = 0;
  int leaves[6] = {0, 0, 0, 0, 0, 0};
  int size = 0;
};

struct LeafSet {
  uint64_t sig = 0;
  int leaves[6] = {0, 0, 0, 0, 0, 0};
  int size = 0;

  bool operator==(const LeafSet& o) const noexcept {
    if (size != o.size || sig != o.sig) return false;
    for (int i = 0; i < size; ++i) {
      if (leaves[i] != o.leaves[i]) return false;
    }
    return true;
  }
};

struct LeafSetHash {
  size_t operator()(const LeafSet& s) const noexcept {
    uint64_t h = 14695981039346656037ULL ^ static_cast<uint64_t>(s.size);
    for (int i = 0; i < s.size; ++i) {
      uint64_t x = static_cast<uint64_t>(static_cast<uint32_t>(s.leaves[i]));
      x = (x ^ (x >> 16)) * 0x45d9f3bULL;
      h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return static_cast<size_t>(h);
  }
};

struct ConnectedCore {
  std::vector<int> inside;  // C, sorted ascending by node ID
  std::vector<int> leaves;  // U, sorted ascending by node ID
  uint64_t uSig = 0;
  std::vector<int> vReq;    // R = V_req(C), sorted ascending by node ID
  int size = 0;
  int r = 0;
};

struct VecHash {
  size_t operator()(const std::vector<int>& v) const noexcept {
    uint64_t h = 14695981039346656037ULL ^ v.size();
    for (int x : v) {
      uint64_t ux = static_cast<uint64_t>(static_cast<uint32_t>(x));
      ux = (ux ^ (ux >> 16)) * 0x45d9f3bULL;
      h ^= ux + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return static_cast<size_t>(h);
  }
};

static inline uint64_t LeafSig(int id) {
  return 1ULL << (static_cast<unsigned>(id) & 63U);
}

static bool IsSubsetSorted(const int* a, int na, const int* b, int nb) {
  int i = 0, j = 0;
  while (i < na && j < nb) {
    if (a[i] == b[j]) {
      ++i;
      ++j;
    } else if (a[i] > b[j]) {
      ++j;
    } else {
      return false;
    }
  }
  return i == na;
}

static bool SortedVectorsDisjoint(const std::vector<int>& a,
                                  const std::vector<int>& b) {
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) return false;
    if (a[i] < b[j]) {
      ++i;
    } else {
      ++j;
    }
  }
  return true;
}

static std::vector<int> SortedUnion(const std::vector<int>& a,
                                    const std::vector<int>& b) {
  std::vector<int> res;
  res.reserve(a.size() + b.size());
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] < b[j]) {
      res.push_back(a[i++]);
    } else if (b[j] < a[i]) {
      res.push_back(b[j++]);
    } else {
      res.push_back(a[i++]);
      ++j;
    }
  }
  while (i < a.size()) res.push_back(a[i++]);
  while (j < b.size()) res.push_back(b[j++]);
  return res;
}

static int SortedUnionSize(const std::vector<int>& a,
                           const std::vector<int>& b) {
  int cnt = 0;
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] < b[j]) {
      ++i;
    } else if (b[j] < a[i]) {
      ++j;
    } else {
      ++i;
      ++j;
    }
    ++cnt;
  }
  cnt += static_cast<int>((a.size() - i) + (b.size() - j));
  return cnt;
}

static inline bool UnionLeafSets(const LeafSet& a, const LeafSet& b, int k,
                                 LeafSet& out) {
  if (__builtin_popcountll(a.sig | b.sig) > k) return false;
  int i = 0, j = 0, sz = 0;
  while (i < a.size && j < b.size) {
    int val;
    if (a.leaves[i] < b.leaves[j]) {
      val = a.leaves[i++];
    } else if (b.leaves[j] < a.leaves[i]) {
      val = b.leaves[j++];
    } else {
      val = a.leaves[i++];
      ++j;
    }
    if (sz == k) return false;
    out.leaves[sz++] = val;
  }
  while (i < a.size) {
    if (sz == k) return false;
    out.leaves[sz++] = a.leaves[i++];
  }
  while (j < b.size) {
    if (sz == k) return false;
    out.leaves[sz++] = b.leaves[j++];
  }
  out.size = sz;
  out.sig = a.sig | b.sig;
  return true;
}

// ============================================================
// CaDiCaL Tseitin Helpers
// ============================================================

static inline void CadicalAddConst(cadical_solver* s, int var, int fCompl) {
  int lits[1] = {Abc_Var2Lit(var, fCompl)};
  cadical_solver_addclause(s, lits, lits + 1);
}

static inline void CadicalAddAnd(cadical_solver* s, int vOut, int v0, int v1,
                                 int c0, int c1) {
  int lits[3];
  lits[0] = Abc_Var2Lit(vOut, 1);
  lits[1] = Abc_Var2Lit(v0, c0);
  cadical_solver_addclause(s, lits, lits + 2);

  lits[0] = Abc_Var2Lit(vOut, 1);
  lits[1] = Abc_Var2Lit(v1, c1);
  cadical_solver_addclause(s, lits, lits + 2);

  lits[0] = Abc_Var2Lit(vOut, 0);
  lits[1] = Abc_Var2Lit(v0, !c0);
  lits[2] = Abc_Var2Lit(v1, !c1);
  cadical_solver_addclause(s, lits, lits + 3);
}

static inline void CadicalAddXor(cadical_solver* s, int vOut, int vA, int vB) {
  int lits[3];
  lits[0] = Abc_Var2Lit(vOut, 1);
  lits[1] = Abc_Var2Lit(vA, 1);
  lits[2] = Abc_Var2Lit(vB, 1);
  cadical_solver_addclause(s, lits, lits + 3);

  lits[0] = Abc_Var2Lit(vOut, 1);
  lits[1] = Abc_Var2Lit(vA, 0);
  lits[2] = Abc_Var2Lit(vB, 0);
  cadical_solver_addclause(s, lits, lits + 3);

  lits[0] = Abc_Var2Lit(vOut, 0);
  lits[1] = Abc_Var2Lit(vA, 1);
  lits[2] = Abc_Var2Lit(vB, 0);
  cadical_solver_addclause(s, lits, lits + 3);

  lits[0] = Abc_Var2Lit(vOut, 0);
  lits[1] = Abc_Var2Lit(vA, 0);
  lits[2] = Abc_Var2Lit(vB, 1);
  cadical_solver_addclause(s, lits, lits + 3);
}

// ============================================================
// Network Metadata (Read-only w.r.t. Abc_Ntk_t)
// ============================================================

struct NtkInfo {
  int nObjMax = 0;
  int constId = 0;
  std::vector<uint8_t> isAnd;
  std::vector<uint8_t> isPi;
  std::vector<uint8_t> drivesPo;
  std::vector<int> fanin0;
  std::vector<int> fanin1;
  std::vector<uint8_t> compl0;
  std::vector<uint8_t> compl1;
  std::vector<std::vector<int>> andFanouts;
  std::vector<int> pis;
  std::vector<int> topoAnds;
  std::vector<int> topoRank;
  struct PoInfo {
    int driverId;
    int compl0;
  };
  std::vector<PoInfo> pos;

  void Build(Abc_Ntk_t* pNtk) {
    nObjMax = Abc_NtkObjNumMax(pNtk);
    Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);
    constId = pConst1 ? Abc_ObjId(pConst1) : 0;

    isAnd.assign(nObjMax, 0);
    isPi.assign(nObjMax, 0);
    drivesPo.assign(nObjMax, 0);
    fanin0.assign(nObjMax, -1);
    fanin1.assign(nObjMax, -1);
    compl0.assign(nObjMax, 0);
    compl1.assign(nObjMax, 0);
    andFanouts.assign(nObjMax, {});
    topoRank.assign(nObjMax, -1);

    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachPi(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      isPi[id] = 1;
      pis.push_back(id);
    }

    std::vector<int> allAnds;
    Abc_AigForEachAnd(pNtk, pObj, i) {
      int id = Abc_ObjId(pObj);
      isAnd[id] = 1;
      allAnds.push_back(id);
      int f0 = Abc_ObjId(Abc_ObjFanin0(pObj));
      int f1 = Abc_ObjId(Abc_ObjFanin1(pObj));
      fanin0[id] = f0;
      fanin1[id] = f1;
      compl0[id] = static_cast<uint8_t>(Abc_ObjFaninC0(pObj));
      compl1[id] = static_cast<uint8_t>(Abc_ObjFaninC1(pObj));
      andFanouts[f0].push_back(id);
      if (f1 != f0) andFanouts[f1].push_back(id);
    }

    for (int id = 0; id < nObjMax; ++id) {
      if (andFanouts[id].size() > 1) {
        std::sort(andFanouts[id].begin(), andFanouts[id].end());
        andFanouts[id].erase(
            std::unique(andFanouts[id].begin(), andFanouts[id].end()),
            andFanouts[id].end());
      }
    }

    Abc_NtkForEachPo(pNtk, pObj, i) {
      int d = Abc_ObjId(Abc_ObjFanin0(pObj));
      int c = Abc_ObjFaninC0(pObj);
      drivesPo[d] = 1;
      pos.push_back({d, c});
    }

    // Custom topological order over ALL internal AND nodes.
    std::vector<uint8_t> vis(nObjMax, 0);
    if (constId >= 0 && constId < nObjMax) vis[constId] = 2;
    for (int pid : pis) vis[pid] = 2;

    struct Frame {
      int id;
      int step;
    };
    std::vector<Frame> st;
    topoAnds.reserve(allAnds.size());
    for (int startId : allAnds) {
      if (vis[startId] == 2) continue;
      st.push_back({startId, 0});
      vis[startId] = 1;
      while (!st.empty()) {
        Frame& fr = st.back();
        int u = fr.id;
        if (fr.step == 0) {
          fr.step = 1;
          int f0 = fanin0[u];
          if (f0 >= 0 && vis[f0] == 0) {
            vis[f0] = 1;
            st.push_back({f0, 0});
          }
        } else if (fr.step == 1) {
          fr.step = 2;
          int f1 = fanin1[u];
          if (f1 >= 0 && vis[f1] == 0) {
            vis[f1] = 1;
            st.push_back({f1, 0});
          }
        } else {
          vis[u] = 2;
          if (isAnd[u]) topoAnds.push_back(u);
          st.pop_back();
        }
      }
    }

    int rank = 0;
    if (constId >= 0 && constId < nObjMax) topoRank[constId] = rank++;
    for (int pid : pis) topoRank[pid] = rank++;
    for (int aid : topoAnds) topoRank[aid] = rank++;
  }
};

// ============================================================
// Reusable Stamp-Based Scratch Workspace
// ============================================================

struct Scratch {
  int stamp = 1;
  int stamp2 = 1;
  std::vector<int> mark;
  std::vector<int> mark2;
  std::vector<int> localIdx;

  void Init(int nObjMax) {
    mark.assign(nObjMax, 0);
    mark2.assign(nObjMax, 0);
    localIdx.assign(nObjMax, -1);
  }

  int NextStamp() {
    if (stamp >= INT_MAX - 4) {
      std::fill(mark.begin(), mark.end(), 0);
      stamp = 1;
    }
    return ++stamp;
  }

  int NextStamp2() {
    if (stamp2 >= INT_MAX - 4) {
      std::fill(mark2.begin(), mark2.end(), 0);
      stamp2 = 1;
    }
    return ++stamp2;
  }
};

// ============================================================
// (K3) Minimality Verification
// ============================================================

static bool CheckK3Array(const NtkInfo& ntk, Scratch& sc, const int* leaves,
                         int nLeaves) {
  if (nLeaves <= 1) return true;

  std::vector<int> stack;
  stack.reserve(32);

  for (int idx = 0; idx < nLeaves; ++idx) {
    int u = leaves[idx];
    if (ntk.isPi[u]) continue;
    if (!ntk.isAnd[u]) return false;

    int minOtherTopo = INT_MAX;
    int sBlock = sc.NextStamp();
    for (int j = 0; j < nLeaves; ++j) {
      if (j == idx) continue;
      int x = leaves[j];
      sc.mark[x] = sBlock;
      if (ntk.topoRank[x] < minOtherTopo) minOtherTopo = ntk.topoRank[x];
    }

    int sVis = sc.NextStamp2();
    stack.clear();
    stack.push_back(u);
    sc.mark2[u] = sVis;
    bool ok = false;

    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      if (ntk.isPi[w] || ntk.topoRank[w] < minOtherTopo) {
        if (w != ntk.constId) {
          ok = true;
          break;
        }
      }
      if (!ntk.isAnd[w]) continue;
      int f0 = ntk.fanin0[w];
      if (sc.mark[f0] != sBlock && sc.mark2[f0] != sVis &&
          f0 != ntk.constId) {
        sc.mark2[f0] = sVis;
        stack.push_back(f0);
      }
      int f1 = ntk.fanin1[w];
      if (sc.mark[f1] != sBlock && sc.mark2[f1] != sVis &&
          f1 != ntk.constId) {
        sc.mark2[f1] = sVis;
        stack.push_back(f1);
      }
    }
    if (!ok) return false;
  }
  return true;
}

static bool CheckK3(const NtkInfo& ntk, Scratch& sc,
                    const std::vector<int>& U) {
  return CheckK3Array(ntk, sc, U.data(), static_cast<int>(U.size()));
}

// ============================================================
// Step 1A: Minimal k-Feasible Cut Enumeration
// ============================================================

static std::vector<std::vector<Cut>> EnumerateMinimalKCuts(const NtkInfo& ntk,
                                                           int k) {
  std::vector<std::vector<Cut>> nodeCuts(ntk.nObjMax);

  if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
    Cut c;
    c.sig = LeafSig(ntk.constId);
    c.leaves[0] = ntk.constId;
    c.size = 1;
    nodeCuts[ntk.constId].push_back(c);
  }

  for (int pid : ntk.pis) {
    Cut c;
    c.sig = LeafSig(pid);
    c.leaves[0] = pid;
    c.size = 1;
    nodeCuts[pid].push_back(c);
  }

  std::vector<Cut> candidates;
  std::vector<Cut> minimal;

  for (int nid : ntk.topoAnds) {
    int f0 = ntk.fanin0[nid];
    int f1 = ntk.fanin1[nid];
    const auto& cuts0 = nodeCuts[f0];
    const auto& cuts1 = nodeCuts[f1];

    candidates.clear();
    for (const Cut& c0 : cuts0) {
      for (const Cut& c1 : cuts1) {
        uint64_t combSig = c0.sig | c1.sig;
        if (__builtin_popcountll(combSig) > k) continue;

        Cut m;
        int i = 0, j = 0, sz = 0;
        bool over = false;
        while (i < c0.size && j < c1.size) {
          int val;
          if (c0.leaves[i] < c1.leaves[j]) {
            val = c0.leaves[i++];
          } else if (c1.leaves[j] < c0.leaves[i]) {
            val = c1.leaves[j++];
          } else {
            val = c0.leaves[i++];
            ++j;
          }
          if (sz == k) {
            over = true;
            break;
          }
          m.leaves[sz++] = val;
        }
        if (over) continue;
        while (i < c0.size) {
          if (sz == k) {
            over = true;
            break;
          }
          m.leaves[sz++] = c0.leaves[i++];
        }
        if (over) continue;
        while (j < c1.size) {
          if (sz == k) {
            over = true;
            break;
          }
          m.leaves[sz++] = c1.leaves[j++];
        }
        if (over) continue;

        m.size = sz;
        m.sig = combSig;
        candidates.push_back(m);
      }
    }

    std::sort(candidates.begin(), candidates.end(),
              [](const Cut& a, const Cut& b) {
                if (a.size != b.size) return a.size < b.size;
                for (int i = 0; i < a.size; ++i) {
                  if (a.leaves[i] != b.leaves[i])
                    return a.leaves[i] < b.leaves[i];
                }
                return false;
              });

    minimal.clear();
    for (const Cut& cand : candidates) {
      bool dominated = false;
      for (const Cut& prev : minimal) {
        if ((prev.sig & cand.sig) != prev.sig) continue;
        if (IsSubsetSorted(prev.leaves, prev.size, cand.leaves, cand.size)) {
          dominated = true;
          break;
        }
      }
      if (!dominated) minimal.push_back(cand);
    }

    Cut triv;
    triv.sig = LeafSig(nid);
    triv.leaves[0] = nid;
    triv.size = 1;
    minimal.push_back(triv);

    nodeCuts[nid].swap(minimal);
  }

  return nodeCuts;
}

// ============================================================
// Step 1B: Unsorted ComputeSpan + Zero-Heap SolveSpan + RejectCache
// ============================================================

static void ComputeSpanUnsorted(const NtkInfo& ntk, Scratch& sc,
                                const LeafSet& U, std::vector<int>& outG,
                                std::vector<int>& queueBuf) {
  outG.clear();
  queueBuf.clear();

  int sLeaf = sc.NextStamp();
  int sReady = sc.NextStamp2();
  if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
    sc.mark2[ntk.constId] = sReady;
  }
  for (int i = 0; i < U.size; ++i) {
    int u = U.leaves[i];
    sc.mark[u] = sLeaf;
    sc.mark2[u] = sReady;
    queueBuf.push_back(u);
  }

  for (size_t qi = 0; qi < queueBuf.size(); ++qi) {
    int w = queueBuf[qi];
    for (int y : ntk.andFanouts[w]) {
      if (sc.mark[y] != sLeaf && sc.mark2[y] != sReady) {
        if (sc.mark2[ntk.fanin0[y]] == sReady &&
            sc.mark2[ntk.fanin1[y]] == sReady) {
          sc.mark2[y] = sReady;
          outG.push_back(y);
          queueBuf.push_back(y);
        }
      }
    }
  }
}

static bool SolveSpan(const NtkInfo& ntk, Scratch& sc, const LeafSet& U,
                      std::vector<int>& G, int k, int l, bool exactSizeK,
                      int& bestSize, std::vector<ConnectedCore>& allCores) {
  int S = static_cast<int>(G.size());
  if (S == 0) return false;

  if (!CheckK3Array(ntk, sc, U.leaves, U.size)) {
    return false;
  }

  if (exactSizeK && S < bestSize) return true;

  // Sort G topologically only when SolveSpan actually runs.
  std::sort(G.begin(), G.end(), [&](int a, int b) {
    return ntk.topoRank[a] < ntk.topoRank[b];
  });

  for (int i = 0; i < S; ++i) sc.localIdx[G[i]] = i;

  auto emitCore = [&](std::vector<int> insideIds, std::vector<int> vReqIds) {
    std::sort(insideIds.begin(), insideIds.end());
    std::sort(vReqIds.begin(), vReqIds.end());
    ConnectedCore core;
    core.size = static_cast<int>(insideIds.size());
    core.r = static_cast<int>(vReqIds.size());
    core.inside = std::move(insideIds);
    core.leaves.assign(U.leaves, U.leaves + U.size);
    core.uSig = U.sig;
    core.vReq = std::move(vReqIds);
    if (core.size > bestSize) bestSize = core.size;
    allCores.push_back(std::move(core));
  };

  uint8_t fullUMask = static_cast<uint8_t>((1u << U.size) - 1u);

  if (S <= 64) {
    uint8_t leafMask[64];
    uint8_t usedU = 0;
    for (int i = 0; i < S; ++i) {
      int nid = G[i];
      int f0 = ntk.fanin0[nid];
      int f1 = ntk.fanin1[nid];
      uint8_t m = 0;
      for (int j = 0; j < U.size; ++j) {
        if (U.leaves[j] == f0 || U.leaves[j] == f1) {
          m |= static_cast<uint8_t>(1u << j);
        }
      }
      leafMask[i] = m;
      usedU |= m;
    }

    if (usedU != fullUMask) {
      for (int id : G) sc.localIdx[id] = -1;
      return true;
    }

    uint8_t extFanout[64];
    uint64_t inFanoutMask[64];
    int vReqG[64];
    int vReqGCnt = 0;
    uint64_t extBits = 0;

    for (int i = 0; i < S; ++i) {
      int nid = G[i];
      bool ext = (ntk.drivesPo[nid] != 0);
      uint64_t fMask = 0;
      for (int y : ntk.andFanouts[nid]) {
        int ly = sc.localIdx[y];
        if (ly < 0) {
          ext = true;
        } else {
          fMask |= (1ULL << ly);
        }
      }
      extFanout[i] = ext ? 1 : 0;
      inFanoutMask[i] = fMask;
      if (ext) extBits |= (1ULL << i);
      if (ext || fMask == 0) {
        vReqG[vReqGCnt++] = nid;
      }
    }

    bool emittedWholeG = false;
    if (vReqGCnt <= l) {
      emittedWholeG = true;
      if (S > bestSize) bestSize = S;
      if (!(exactSizeK || vReqGCnt == l) || S >= bestSize) {
        std::vector<int> insideIds(G.begin(), G.end());
        std::vector<int> vReqIds(vReqG, vReqG + vReqGCnt);
        emitCore(std::move(insideIds), std::move(vReqIds));
      }
      if (exactSizeK) {
        for (int id : G) sc.localIdx[id] = -1;
        return true;
      }
    }

    uint64_t tfi[64];
    uint8_t tfiLeaf[64];
    uint8_t tfiSize[64];
    uint8_t tfiMinRoots[64];
    int cands[64];
    int nCands = 0;

    for (int i = 0; i < S; ++i) {
      uint64_t mask = (1ULL << i);
      uint8_t lm = leafMask[i];
      int l0 = sc.localIdx[ntk.fanin0[G[i]]];
      if (l0 >= 0) {
        mask |= tfi[l0];
        lm |= tfiLeaf[l0];
      }
      int l1 = sc.localIdx[ntk.fanin1[G[i]]];
      if (l1 >= 0) {
        mask |= tfi[l1];
        lm |= tfiLeaf[l1];
      }
      tfi[i] = mask;
      tfiLeaf[i] = lm;
      tfiSize[i] = static_cast<uint8_t>(__builtin_popcountll(mask));
      int minR = __builtin_popcountll(mask & extBits) + (extFanout[i] ? 0 : 1);
      tfiMinRoots[i] = static_cast<uint8_t>(minR);
      if (minR <= l) cands[nCands++] = i;
    }

    std::sort(cands, cands + nCands, [&](int a, int b) {
      if (tfiSize[a] != tfiSize[b]) return tfiSize[a] > tfiSize[b];
      return tfiMinRoots[a] < tfiMinRoots[b];
    });

    auto dfs64 = [&](auto& self, int idx, uint64_t cCur, uint64_t tCur,
                     uint8_t uCur, int tCount) -> void {
      int curFixed = __builtin_popcountll((cCur & extBits) | tCur);
      int curSize = __builtin_popcountll(cCur);

      for (int i = idx; i < nCands; ++i) {
        int node = cands[i];
        if ((cCur >> node) & 1ULL) continue;
        if (exactSizeK) {
          long long ub = static_cast<long long>(curSize) +
                         static_cast<long long>(l - curFixed) *
                             static_cast<long long>(tfiSize[node]);
          if (ub < bestSize) break;
        }

        uint64_t cNxt = cCur | tfi[node];
        uint64_t tNxt = tCur | (1ULL << node);
        uint64_t fixedMask = (cNxt & extBits) | tNxt;
        int fixedCnt = __builtin_popcountll(fixedMask);
        if (fixedCnt > l) continue;

        int nxtSize = __builtin_popcountll(cNxt);
        if (fixedCnt == l && nxtSize < bestSize) continue;

        uint8_t uNxt = uCur | tfiLeaf[node];
        if (uNxt == fullUMask && !(emittedWholeG && nxtSize == S)) {
          if (!(exactSizeK || fixedCnt == l) || nxtSize >= bestSize) {
            uint64_t vReqMask = fixedMask;
            int vReqCnt = fixedCnt;
            uint64_t rem = cNxt & ~fixedMask;
            while (rem && vReqCnt <= l) {
              int j = __builtin_ctzll(rem);
              rem &= (rem - 1);
              if (inFanoutMask[j] & ~cNxt) {
                vReqMask |= (1ULL << j);
                ++vReqCnt;
              }
            }
            if (vReqCnt <= l && !(vReqCnt == l && nxtSize < bestSize)) {
              std::vector<int> insideIds;
              insideIds.reserve(nxtSize);
              uint64_t tmp = cNxt;
              while (tmp) {
                int j = __builtin_ctzll(tmp);
                tmp &= (tmp - 1);
                insideIds.push_back(G[j]);
              }
              std::vector<int> vReqIds;
              vReqIds.reserve(vReqCnt);
              tmp = vReqMask;
              while (tmp) {
                int j = __builtin_ctzll(tmp);
                tmp &= (tmp - 1);
                vReqIds.push_back(G[j]);
              }
              emitCore(std::move(insideIds), std::move(vReqIds));
            }
          }
        }

        if (tCount + 1 < l && fixedCnt < l) {
          self(self, i + 1, cNxt, tNxt, uNxt, tCount + 1);
        }
      }
    };

    dfs64(dfs64, 0, 0ULL, 0ULL, 0, 0);
  } else {
    std::vector<uint8_t> leafMask(S, 0);
    uint8_t usedU = 0;
    for (int i = 0; i < S; ++i) {
      int nid = G[i];
      int f0 = ntk.fanin0[nid];
      int f1 = ntk.fanin1[nid];
      uint8_t m = 0;
      for (int j = 0; j < U.size; ++j) {
        if (U.leaves[j] == f0 || U.leaves[j] == f1) {
          m |= static_cast<uint8_t>(1u << j);
        }
      }
      leafMask[i] = m;
      usedU |= m;
    }

    if (usedU != fullUMask) {
      for (int id : G) sc.localIdx[id] = -1;
      return true;
    }

    std::vector<uint8_t> extFanout(S, 0);
    std::vector<std::vector<int>> inFanouts(S);
    std::vector<int> vReqG;
    vReqG.reserve(S);

    for (int i = 0; i < S; ++i) {
      int nid = G[i];
      bool ext = (ntk.drivesPo[nid] != 0);
      for (int y : ntk.andFanouts[nid]) {
        int ly = sc.localIdx[y];
        if (ly < 0) {
          ext = true;
        } else {
          inFanouts[i].push_back(ly);
        }
      }
      extFanout[i] = ext ? 1 : 0;
      if (ext || inFanouts[i].empty()) vReqG.push_back(nid);
    }

    bool emittedWholeG = false;
    if (static_cast<int>(vReqG.size()) <= l) {
      emittedWholeG = true;
      int vrCnt = static_cast<int>(vReqG.size());
      if (S > bestSize) bestSize = S;
      if (!(exactSizeK || vrCnt == l) || S >= bestSize) {
        emitCore(G, std::move(vReqG));
      }
      if (exactSizeK) {
        for (int id : G) sc.localIdx[id] = -1;
        return true;
      }
    }

    int nWords = (S + 63) >> 6;
    std::vector<uint64_t> extBits(nWords, 0);
    for (int i = 0; i < S; ++i) {
      if (extFanout[i]) extBits[i >> 6] |= (1ULL << (i & 63));
    }

    std::vector<uint64_t> tfiAll(static_cast<size_t>(S) * nWords, 0);
    std::vector<uint8_t> tfiLeaf(S, 0);
    std::vector<int> tfiSize(S, 0);
    std::vector<int> tfiMinRoots(S, 0);
    std::vector<int> cands;
    cands.reserve(S);

    for (int i = 0; i < S; ++i) {
      uint64_t* dst = &tfiAll[static_cast<size_t>(i) * nWords];
      dst[i >> 6] |= (1ULL << (i & 63));
      uint8_t lm = leafMask[i];

      int l0 = sc.localIdx[ntk.fanin0[G[i]]];
      if (l0 >= 0) {
        const uint64_t* src0 = &tfiAll[static_cast<size_t>(l0) * nWords];
        for (int w = 0; w < nWords; ++w) dst[w] |= src0[w];
        lm |= tfiLeaf[l0];
      }
      int l1 = sc.localIdx[ntk.fanin1[G[i]]];
      if (l1 >= 0) {
        const uint64_t* src1 = &tfiAll[static_cast<size_t>(l1) * nWords];
        for (int w = 0; w < nWords; ++w) dst[w] |= src1[w];
        lm |= tfiLeaf[l1];
      }

      int sz = 0;
      int extCnt = 0;
      for (int w = 0; w < nWords; ++w) {
        sz += __builtin_popcountll(dst[w]);
        extCnt += __builtin_popcountll(dst[w] & extBits[w]);
      }
      tfiLeaf[i] = lm;
      tfiSize[i] = sz;
      int minR = extCnt + (extFanout[i] ? 0 : 1);
      tfiMinRoots[i] = minR;
      if (minR <= l) cands.push_back(i);
    }

    std::sort(cands.begin(), cands.end(), [&](int a, int b) {
      if (tfiSize[a] != tfiSize[b]) return tfiSize[a] > tfiSize[b];
      return tfiMinRoots[a] < tfiMinRoots[b];
    });

    int nCands = static_cast<int>(cands.size());
    std::vector<std::vector<uint64_t>> cStack(
        l + 1, std::vector<uint64_t>(nWords, 0));
    std::vector<std::vector<uint64_t>> tStack(
        l + 1, std::vector<uint64_t>(nWords, 0));
    std::vector<uint64_t> fixedMask(nWords, 0);
    std::vector<uint64_t> vReqMask(nWords, 0);

    auto dfsBig = [&](auto& self, int idx, uint8_t uCur, int curSize,
                      int curFixed, int depth) -> void {
      const uint64_t* cCur = cStack[depth].data();
      const uint64_t* tCur = tStack[depth].data();

      for (int i = idx; i < nCands; ++i) {
        int node = cands[i];
        if ((cCur[node >> 6] >> (node & 63)) & 1ULL) continue;
        if (exactSizeK) {
          long long ub = static_cast<long long>(curSize) +
                         static_cast<long long>(l - curFixed) *
                             static_cast<long long>(tfiSize[node]);
          if (ub < bestSize) break;
        }

        uint64_t* cNxt = cStack[depth + 1].data();
        uint64_t* tNxt = tStack[depth + 1].data();
        const uint64_t* nodeTfi =
            &tfiAll[static_cast<size_t>(node) * nWords];

        int nxtSize = 0;
        int fixedCnt = 0;
        for (int w = 0; w < nWords; ++w) {
          uint64_t cn = cCur[w] | nodeTfi[w];
          uint64_t tn = tCur[w];
          if (w == (node >> 6)) tn |= (1ULL << (node & 63));
          cNxt[w] = cn;
          tNxt[w] = tn;
          uint64_t fm = (cn & extBits[w]) | tn;
          fixedMask[w] = fm;
          nxtSize += __builtin_popcountll(cn);
          fixedCnt += __builtin_popcountll(fm);
        }
        if (fixedCnt > l) continue;
        if (fixedCnt == l && nxtSize < bestSize) continue;

        uint8_t uNxt = uCur | tfiLeaf[node];
        if (uNxt == fullUMask && !(emittedWholeG && nxtSize == S)) {
          if (!(exactSizeK || fixedCnt == l) || nxtSize >= bestSize) {
            int vReqCnt = fixedCnt;
            for (int w = 0; w < nWords; ++w) vReqMask[w] = fixedMask[w];
            for (int w = 0; w < nWords && vReqCnt <= l; ++w) {
              uint64_t rem = cNxt[w] & ~fixedMask[w];
              while (rem && vReqCnt <= l) {
                int b = __builtin_ctzll(rem);
                rem &= (rem - 1);
                int j = (w << 6) | b;
                for (int fo : inFanouts[j]) {
                  if (!((cNxt[fo >> 6] >> (fo & 63)) & 1ULL)) {
                    vReqMask[w] |= (1ULL << b);
                    ++vReqCnt;
                    break;
                  }
                }
              }
            }
            if (vReqCnt <= l && !(vReqCnt == l && nxtSize < bestSize)) {
              std::vector<int> insideIds;
              insideIds.reserve(nxtSize);
              std::vector<int> vReqIds;
              vReqIds.reserve(vReqCnt);
              for (int w = 0; w < nWords; ++w) {
                uint64_t tmp = cNxt[w];
                while (tmp) {
                  int b = __builtin_ctzll(tmp);
                  tmp &= (tmp - 1);
                  insideIds.push_back(G[(w << 6) | b]);
                }
                tmp = vReqMask[w];
                while (tmp) {
                  int b = __builtin_ctzll(tmp);
                  tmp &= (tmp - 1);
                  vReqIds.push_back(G[(w << 6) | b]);
                }
              }
              emitCore(std::move(insideIds), std::move(vReqIds));
            }
          }
        }

        if (depth + 1 < l && fixedCnt < l) {
          self(self, i + 1, uNxt, nxtSize, fixedCnt, depth + 1);
        }
      }
    };

    dfsBig(dfsBig, 0, 0, 0, 0, 0);
  }

  for (int id : G) sc.localIdx[id] = -1;
  return true;
}

// ============================================================
// Step 1C Helper: Pre-Seed BestSize Bound & Final MaxInsideSets
// ============================================================

struct MaxInsideSet {
  std::vector<int> inside;  // C, sorted ascending
  std::vector<int> leaves;  // U, sorted ascending
  std::vector<int> vReq;    // R = V_req(C), sorted ascending
};

static int ComputeBestSizeBound(const NtkInfo& ntk, Scratch& sc,
                                const std::vector<ConnectedCore>& cores, int k,
                                int l) {
  if (cores.empty()) return 0;
  int maxByR[5] = {0, 0, 0, 0, 0};
  int bestSize = 0;
  for (const auto& c : cores) {
    if (c.size > bestSize) bestSize = c.size;
    for (int r = c.r; r <= l; ++r) {
      if (c.size > maxByR[r]) maxByR[r] = c.size;
    }
  }
  int maxSum[5] = {0, 0, 0, 0, 0};
  for (int rem = 1; rem <= l; ++rem) {
    int best = 0;
    for (int t = 1; t <= rem; ++t) {
      if (maxByR[t] > 0) {
        best = std::max(best, maxByR[t] + maxSum[rem - t]);
      }
    }
    maxSum[rem] = best;
  }

  std::vector<int> order;
  order.reserve(cores.size());
  for (int i = 0; i < static_cast<int>(cores.size()); ++i) {
    if (cores[i].size + maxSum[l - cores[i].r] >= bestSize) {
      order.push_back(i);
    }
  }
  std::sort(order.begin(), order.end(), [&](int a, int b) {
    if (cores[a].size != cores[b].size) return cores[a].size > cores[b].size;
    return cores[a].r < cores[b].r;
  });

  int nOrd = static_cast<int>(order.size());
  auto dfs = [&](auto& self, int idx, const std::vector<int>& cAcc,
                 const std::vector<int>& uAcc, uint64_t uSig, int curSize,
                 int curR, int depth) -> void {
    if (curSize > bestSize && depth > 0) {
      if (depth == 1 || CheckK3(ntk, sc, uAcc)) {
        bestSize = curSize;
      }
    }
    if (curR >= l || idx >= nOrd) return;

    for (int i = idx; i < nOrd; ++i) {
      const ConnectedCore& core = cores[order[i]];
      long long ub =
          static_cast<long long>(curSize) +
          static_cast<long long>(l - curR) * static_cast<long long>(core.size);
      if (ub <= bestSize) break;
      if (curR + core.r > l) continue;
      if (curSize + core.size + maxSum[l - curR - core.r] <= bestSize) continue;

      if (depth > 0) {
        if (__builtin_popcountll(uSig | core.uSig) > k) continue;
        if (SortedUnionSize(uAcc, core.leaves) > k) continue;
        if (!SortedVectorsDisjoint(cAcc, core.inside)) continue;
        if (!SortedVectorsDisjoint(uAcc, core.inside)) continue;
        if (!SortedVectorsDisjoint(core.leaves, cAcc)) continue;
      }

      if (depth == 0) {
        self(self, i + 1, core.inside, core.leaves, core.uSig, core.size,
             core.r, 1);
      } else {
        std::vector<int> cNxt = SortedUnion(cAcc, core.inside);
        std::vector<int> uNxt = SortedUnion(uAcc, core.leaves);
        self(self, i + 1, std::move(cNxt), std::move(uNxt), uSig | core.uSig,
             curSize + core.size, curR + core.r, depth + 1);
      }
    }
  };

  std::vector<int> emptyVec;
  dfs(dfs, 0, emptyVec, emptyVec, 0ULL, 0, 0, 0);
  return bestSize;
}

static std::vector<ConnectedCore> EnumerateConnectedCores(
    const NtkInfo& ntk, Scratch& sc,
    const std::vector<std::vector<Cut>>& nodeCuts, int k, int l) {
  std::vector<ConnectedCore> allCores;
  std::unordered_set<LeafSet, LeafSetHash> seenLeafSets;

  std::vector<LeafSet> smallLeafSets;
  std::vector<LeafSet> fullLeafSets;

  for (int v : ntk.topoAnds) {
    const auto& cuts = nodeCuts[v];
    for (const Cut& c : cuts) {
      if (c.size == 1 && c.leaves[0] == v) continue;
      LeafSet ls;
      ls.size = c.size;
      ls.sig = c.sig;
      for (int i = 0; i < c.size; ++i) ls.leaves[i] = c.leaves[i];
      if (!seenLeafSets.insert(ls).second) continue;
      if (ls.size < k) {
        smallLeafSets.push_back(ls);
      } else {
        fullLeafSets.push_back(ls);
      }
    }
  }

  int bestSize = 0;
  std::vector<int> G;
  std::vector<int> queueBuf;

  // 1. Layer 1 with |U| < k.
  std::vector<LeafSet> validSmallSets;
  std::vector<std::vector<int>> branchingSets(ntk.nObjMax);
  for (const LeafSet& ls : smallLeafSets) {
    ComputeSpanUnsorted(ntk, sc, ls, G, queueBuf);
    if (G.empty()) continue;
    bool k3Ok = SolveSpan(ntk, sc, ls, G, k, l, false, bestSize, allCores);
    if (k3Ok && l >= 2) {
      bool hasBranch = false;
      for (int w : G) {
        if (ntk.andFanouts[w].size() >= 2) {
          hasBranch = true;
          break;
        }
      }
      if (hasBranch) {
        int vIdx = static_cast<int>(validSmallSets.size());
        validSmallSets.push_back(ls);
        for (int w : G) {
          if (ntk.andFanouts[w].size() >= 2) {
            branchingSets[w].push_back(vIdx);
          }
        }
      }
    }
  }

  // 2. Layer 1 with |U| == k.
  for (const LeafSet& ls : fullLeafSets) {
    ComputeSpanUnsorted(ntk, sc, ls, G, queueBuf);
    if (static_cast<int>(G.size()) < bestSize) continue;
    SolveSpan(ntk, sc, ls, G, k, l, true, bestSize, allCores);
  }

  // 3. Pre-seed bestSize via quick Step 1C pass on Layer-1 cores.
  if (l >= 2 && !allCores.empty()) {
    int bound = ComputeBestSizeBound(ntk, sc, allCores, k, l);
    if (bound > bestSize) bestSize = bound;
  }

  // 4. Layered Unique-Leaf-Set BFS for depth 2 .. l with direct-mapped RejectCache.
  int nValidSmall = static_cast<int>(validSmallSets.size());
  if (l >= 2 && nValidSmall > 0) {
    struct RejectSlot {
      LeafSet key;
      int spanSize = -1;
      bool valid = false;
    };
    constexpr size_t kRejectMask = (1u << 18) - 1u;
    std::vector<RejectSlot> rejectCache(kRejectMask + 1);
    LeafSetHash lsHasher;

    std::vector<LeafSet> curLayer = validSmallSets;
    std::vector<LeafSet> nextLayer;
    std::vector<int> candStamp(nValidSmall, 0);
    std::vector<int> gNew;
    int curStamp = 0;

    for (int depth = 2; depth <= l; ++depth) {
      bool isLastDepth = (depth == l);
      nextLayer.clear();
      for (const LeafSet& uCur : curLayer) {
        ComputeSpanUnsorted(ntk, sc, uCur, G, queueBuf);
        if (G.empty()) continue;

        if (++curStamp == INT_MAX - 2) {
          std::fill(candStamp.begin(), candStamp.end(), 0);
          curStamp = 1;
        }

        for (int w : G) {
          if (ntk.andFanouts[w].size() < 2) continue;
          for (int addIdx : branchingSets[w]) {
            if (candStamp[addIdx] == curStamp) continue;
            candStamp[addIdx] = curStamp;

            const LeafSet& uAdd = validSmallSets[addIdx];
            LeafSet uNew;
            if (!UnionLeafSets(uCur, uAdd, k, uNew)) continue;
            if (uNew.size == uCur.size || uNew.size == uAdd.size) continue;
            if (seenLeafSets.find(uNew) != seenLeafSets.end()) continue;

            if (uNew.size == k || isLastDepth) {
              size_t rh = lsHasher(uNew) & kRejectMask;
              if (rejectCache[rh].valid && rejectCache[rh].key == uNew &&
                  rejectCache[rh].spanSize < bestSize) {
                continue;
              }
              ComputeSpanUnsorted(ntk, sc, uNew, gNew, queueBuf);
              if (static_cast<int>(gNew.size()) < bestSize) {
                rejectCache[rh] = {uNew, static_cast<int>(gNew.size()), true};
                continue;
              }
              seenLeafSets.insert(uNew);
              SolveSpan(ntk, sc, uNew, gNew, k, l, true, bestSize, allCores);
            } else {
              seenLeafSets.insert(uNew);
              ComputeSpanUnsorted(ntk, sc, uNew, gNew, queueBuf);
              bool k3Ok = SolveSpan(ntk, sc, uNew, gNew, k, l, false, bestSize,
                                    allCores);
              if (k3Ok && !gNew.empty()) {
                bool hasBranch = false;
                for (int gw : gNew) {
                  if (ntk.andFanouts[gw].size() >= 2) {
                    hasBranch = true;
                    break;
                  }
                }
                if (hasBranch) nextLayer.push_back(uNew);
              }
            }
          }
        }
      }
      curLayer.swap(nextLayer);
      if (curLayer.empty()) break;
    }
  }

  return allCores;
}

static std::vector<MaxInsideSet> FindMaxInsideSets(
    const NtkInfo& ntk, Scratch& sc, std::vector<ConnectedCore>& cores, int k,
    int l) {
  std::vector<MaxInsideSet> bestSets;
  if (cores.empty()) return bestSets;

  int maxByR[5] = {0, 0, 0, 0, 0};
  int bestSize = 0;
  for (const auto& c : cores) {
    if (c.size > bestSize) bestSize = c.size;
    for (int r = c.r; r <= l; ++r) {
      if (c.size > maxByR[r]) maxByR[r] = c.size;
    }
  }

  int maxSum[5] = {0, 0, 0, 0, 0};
  for (int rem = 1; rem <= l; ++rem) {
    int best = 0;
    for (int t = 1; t <= rem; ++t) {
      if (maxByR[t] > 0) {
        best = std::max(best, maxByR[t] + maxSum[rem - t]);
      }
    }
    maxSum[rem] = best;
  }

  size_t writeIdx = 0;
  for (size_t i = 0; i < cores.size(); ++i) {
    if (cores[i].size + maxSum[l - cores[i].r] >= bestSize) {
      if (writeIdx != i) cores[writeIdx] = std::move(cores[i]);
      ++writeIdx;
    }
  }
  cores.resize(writeIdx);
  if (cores.empty()) return bestSets;

  std::sort(cores.begin(), cores.end(),
            [](const ConnectedCore& a, const ConnectedCore& b) {
              if (a.size != b.size) return a.size > b.size;
              return a.r < b.r;
            });

  std::unordered_set<std::vector<int>, VecHash> bestSeen;
  int nCores = static_cast<int>(cores.size());
  bestSize = 0;

  auto dfs = [&](auto& self, int idx, const std::vector<int>& cAcc,
                 const std::vector<int>& uAcc, uint64_t uSig,
                 const std::vector<int>& rAcc, int curSize, int curR,
                 int depth) -> void {
    if (curSize >= bestSize && depth > 0) {
      if (depth == 1 || CheckK3(ntk, sc, uAcc)) {
        if (curSize > bestSize) {
          bestSize = curSize;
          bestSets.clear();
          bestSeen.clear();
        }
        if (bestSeen.insert(cAcc).second) {
          bestSets.push_back({cAcc, uAcc, rAcc});
        }
      }
    }

    if (curR >= l || idx >= nCores) return;

    for (int i = idx; i < nCores; ++i) {
      const ConnectedCore& core = cores[i];
      long long ub =
          static_cast<long long>(curSize) +
          static_cast<long long>(l - curR) * static_cast<long long>(core.size);
      if (ub < bestSize) break;

      if (curR + core.r > l) continue;
      if (curSize + core.size + maxSum[l - curR - core.r] < bestSize) continue;

      if (depth > 0) {
        if (__builtin_popcountll(uSig | core.uSig) > k) continue;
        if (SortedUnionSize(uAcc, core.leaves) > k) continue;
        if (!SortedVectorsDisjoint(cAcc, core.inside)) continue;
        if (!SortedVectorsDisjoint(uAcc, core.inside)) continue;
        if (!SortedVectorsDisjoint(core.leaves, cAcc)) continue;
      }

      if (depth == 0) {
        self(self, i + 1, core.inside, core.leaves, core.uSig, core.vReq,
             core.size, core.r, 1);
      } else {
        std::vector<int> cNxt = SortedUnion(cAcc, core.inside);
        std::vector<int> uNxt = SortedUnion(uAcc, core.leaves);
        std::vector<int> rNxt = SortedUnion(rAcc, core.vReq);
        self(self, i + 1, std::move(cNxt), std::move(uNxt), uSig | core.uSig,
             std::move(rNxt), curSize + core.size, curR + core.r, depth + 1);
      }
    }
  };

  std::vector<int> emptyVec;
  dfs(dfs, 0, emptyVec, emptyVec, 0ULL, emptyVec, 0, 0, 0);
  return bestSets;
}

// ============================================================
// Step 2: V5 4-Stage Exact Flexibility Engine
//   Stage 0: 64-Word Arithmetic Bit-Width Sweep + Hot-Pattern Pool (32w)
//   Stage 1: Theorem K Dual-Output CEC on Tiny TFO(R) + S_diff Support
//   Stage 2: Tier 1 Persistent Base CaDiCaL Reachability / SDC Check
//   Stage 3A: Tier 2 Cnf_Derive 4-LUT CaDiCaL (4,000 confs)
//   Stage 3B: Tier 3 Theorem-K pTfoClean + Cnf_Derive(0) + Level-0 CaDiCaL
// ============================================================

struct Step2Context {
  static constexpr int kStaticWords = 64;
  static constexpr int kMaxHotWords = 32;

  const NtkInfo& ntk;
  std::vector<uint64_t> origSim;  // [id * kStaticWords + word]
  std::vector<std::vector<uint64_t>> hotSim;
  std::vector<uint64_t> diffSim;  // [id]
  uint64_t hotRng = 0x517cc1b727220a95ULL;

  cadical_solver* pBaseSat = nullptr;
  std::vector<int> baseVar;
  int nBaseVars = 0;

  explicit Step2Context(const NtkInfo& ntkRef) : ntk(ntkRef) {
    origSim.assign(static_cast<size_t>(ntk.nObjMax) * kStaticWords, 0ULL);
    diffSim.assign(ntk.nObjMax, 0ULL);
    baseVar.assign(ntk.nObjMax, -1);

    if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
      for (int w = 0; w < kStaticWords; ++w) {
        origSim[static_cast<size_t>(ntk.constId) * kStaticWords + w] = ~0ULL;
      }
    }

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    auto nextRand64 = [&]() -> uint64_t {
      rng += 0x9e3779b97f4a7c15ULL;
      uint64_t z = rng;
      z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
      z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
      return z ^ (z >> 31);
    };

    int nPis = static_cast<int>(ntk.pis.size());
    int half = std::max(1, nPis / 2);
    int nHigh = std::max(1, nPis - half);

    for (int piIdx = 0; piIdx < nPis; ++piIdx) {
      int pid = ntk.pis[piIdx];
      size_t base = static_cast<size_t>(pid) * kStaticWords;

      // Words 0..31: uniform 50% random
      for (int w = 0; w < 32; ++w) origSim[base + w] = nextRand64();

      // Words 32..39: multi-density biased patterns
      uint64_t r1 = nextRand64(), r2 = nextRand64(), r3 = nextRand64(),
               r4 = nextRand64(), r5 = nextRand64();
      origSim[base + 32] = r1 & r2;
      origSim[base + 33] = ~(r1 & r2);
      origSim[base + 34] = r1 & r2 & r3;
      origSim[base + 35] = ~(r1 & r2 & r3);
      origSim[base + 36] = r1 & r2 & r3 & r4;
      origSim[base + 37] = ~(r1 & r2 & r3 & r4);
      origSim[base + 38] = r1 & r2 & r3 & r4 & r5;
      origSim[base + 39] = ~(r1 & r2 & r3 & r4 & r5);

      // Words 40..47: single-bus bit-width sweep
      for (int kWord = 0; kWord < 8; ++kWord) {
        uint64_t val = 0ULL;
        uint64_t rnd = nextRand64();
        bool lsbFirst = (kWord < 4);
        bool forceMsb = ((kWord & 3) < 2);
        for (int b = 0; b < 64; ++b) {
          int w = (b % nPis) + 1;
          uint64_t bit = 0;
          if (lsbFirst) {
            if (piIdx < w) {
              bit = (forceMsb && piIdx == w - 1) ? 1ULL : ((rnd >> b) & 1ULL);
            }
          } else {
            if (piIdx >= nPis - w) {
              bit = (forceMsb && piIdx == nPis - w) ? 1ULL
                                                    : ((rnd >> b) & 1ULL);
            }
          }
          val |= (bit << b);
        }
        origSim[base + 40 + kWord] = val;
      }

      // Words 48..59: two-operand (H0, H1) bit-width sweep
      // 48..51: H0 random, H1 bit-width swept
      for (int kWord = 0; kWord < 4; ++kWord) {
        uint64_t rnd = nextRand64();
        if (piIdx < half) {
          origSim[base + 48 + kWord] = rnd;
        } else {
          int hIdx = piIdx - half;
          uint64_t val = 0ULL;
          bool lsbFirst = (kWord < 2);
          bool forceMsb = ((kWord & 1) == 0);
          for (int b = 0; b < 64; ++b) {
            int w = (b % nHigh) + 1;
            uint64_t bit = 0;
            if (lsbFirst) {
              if (hIdx < w) {
                bit = (forceMsb && hIdx == w - 1) ? 1ULL : ((rnd >> b) & 1ULL);
              }
            } else {
              if (hIdx >= nHigh - w) {
                bit = (forceMsb && hIdx == nHigh - w) ? 1ULL
                                                      : ((rnd >> b) & 1ULL);
              }
            }
            val |= (bit << b);
          }
          origSim[base + 48 + kWord] = val;
        }
      }
      // 52..55: H1 random, H0 bit-width swept
      for (int kWord = 0; kWord < 4; ++kWord) {
        uint64_t rnd = nextRand64();
        if (piIdx >= half) {
          origSim[base + 52 + kWord] = rnd;
        } else {
          uint64_t val = 0ULL;
          bool lsbFirst = (kWord < 2);
          bool forceMsb = ((kWord & 1) == 0);
          for (int b = 0; b < 64; ++b) {
            int w = (b % half) + 1;
            uint64_t bit = 0;
            if (lsbFirst) {
              if (piIdx < w) {
                bit = (forceMsb && piIdx == w - 1) ? 1ULL : ((rnd >> b) & 1ULL);
              }
            } else {
              if (piIdx >= half - w) {
                bit = (forceMsb && piIdx == half - w) ? 1ULL
                                                      : ((rnd >> b) & 1ULL);
              }
            }
            val |= (bit << b);
          }
          origSim[base + 52 + kWord] = val;
        }
      }
      // 56..59: both H0 and H1 bit-width swept with w_small <= w_large
      for (int kWord = 0; kWord < 4; ++kWord) {
        uint64_t rnd = nextRand64();
        uint64_t val = 0ULL;
        bool swapOps = (kWord >= 2);
        bool lsbFirst = ((kWord & 1) == 0);
        for (int b = 0; b < 64; ++b) {
          int wLarge = (b % std::max(half, nHigh)) + 1;
          int wSmall = ((b * 7) % wLarge) + 1;
          int w0 = swapOps ? std::min(half, wSmall) : std::min(half, wLarge);
          int w1 = swapOps ? std::min(nHigh, wLarge) : std::min(nHigh, wSmall);
          uint64_t bit = 0;
          if (piIdx < half) {
            if (lsbFirst) {
              if (piIdx < w0)
                bit = (piIdx == w0 - 1) ? 1ULL : ((rnd >> b) & 1ULL);
            } else {
              if (piIdx >= half - w0)
                bit = (piIdx == half - w0) ? 1ULL : ((rnd >> b) & 1ULL);
            }
          } else {
            int hIdx = piIdx - half;
            if (lsbFirst) {
              if (hIdx < w1)
                bit = (hIdx == w1 - 1) ? 1ULL : ((rnd >> b) & 1ULL);
            } else {
              if (hIdx >= nHigh - w1)
                bit = (hIdx == nHigh - w1) ? 1ULL : ((rnd >> b) & 1ULL);
            }
          }
          val |= (bit << b);
        }
        origSim[base + 56 + kWord] = val;
      }

      // Words 60..63: boundary & walking-1 patterns
      origSim[base + 60] = (piIdx < half) ? nextRand64() : 0ULL;
      origSim[base + 61] = (piIdx >= half) ? nextRand64() : 0ULL;
      uint64_t walk = (piIdx < 64) ? (1ULL << piIdx) : 0ULL;
      origSim[base + 62] = walk | 0xAAAAAAAAAAAAAAAAULL;
      origSim[base + 63] =
          ((piIdx & 1) ? 0xFFFFFFFF00000000ULL : 0x00000000FFFFFFFFULL);
      origSim[base + 63] &= ~3ULL;
      origSim[base + 63] |= 2ULL;  // bit 0 = all-0, bit 1 = all-1
    }

    for (int nid : ntk.topoAnds) {
      size_t off0 = static_cast<size_t>(ntk.fanin0[nid]) * kStaticWords;
      size_t off1 = static_cast<size_t>(ntk.fanin1[nid]) * kStaticWords;
      size_t offN = static_cast<size_t>(nid) * kStaticWords;
      uint64_t c0m = ntk.compl0[nid] ? ~0ULL : 0ULL;
      uint64_t c1m = ntk.compl1[nid] ? ~0ULL : 0ULL;
      for (int w = 0; w < kStaticWords; ++w) {
        origSim[offN + w] =
            (origSim[off0 + w] ^ c0m) & (origSim[off1 + w] ^ c1m);
      }
    }
  }

  ~Step2Context() {
    if (pBaseSat) cadical_solver_delete(pBaseSat);
  }

  uint64_t NextHotRand() {
    hotRng += 0x9e3779b97f4a7c15ULL;
    uint64_t z = hotRng;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }

  void AddHotWitness(const std::vector<int>& piIds,
                     const std::vector<uint8_t>& piVals) {
    if (static_cast<int>(hotSim.size()) >= kMaxHotWords) return;
    if (ntk.pis.empty()) return;

    std::vector<uint64_t> simWord(ntk.nObjMax, 0ULL);
    if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
      simWord[ntk.constId] = ~0ULL;
    }
    for (int pid : ntk.pis) {
      uint64_t baseBit = NextHotRand() & 1ULL;
      simWord[pid] = baseBit ? ~0ULL : 0ULL;
    }
    for (size_t i = 0; i < piIds.size(); ++i) {
      simWord[piIds[i]] = piVals[i] ? ~0ULL : 0ULL;
    }
    int nPis = static_cast<int>(ntk.pis.size());
    // Bit 0: exact x*; Bits 1..31: 1-bit flips; Bits 32..47: 2-bit flips;
    // Bits 48..63: 1..4 bit flips.
    for (int b = 1; b < 64; ++b) {
      int nFlips = 1;
      if (b >= 32 && b < 48) {
        nFlips = 2;
      } else if (b >= 48) {
        nFlips = 1 + (b & 3);
      }
      for (int f = 0; f < nFlips; ++f) {
        int rPi = ntk.pis[static_cast<size_t>(NextHotRand() % nPis)];
        simWord[rPi] ^= (1ULL << b);
      }
    }
    for (int nid : ntk.topoAnds) {
      uint64_t v0 = simWord[ntk.fanin0[nid]] ^ (ntk.compl0[nid] ? ~0ULL : 0ULL);
      uint64_t v1 = simWord[ntk.fanin1[nid]] ^ (ntk.compl1[nid] ? ~0ULL : 0ULL);
      simWord[nid] = v0 & v1;
    }
    hotSim.push_back(std::move(simWord));
  }

  cadical_solver* EnsureBaseSat() {
    if (!pBaseSat) {
      int v = 0;
      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
        baseVar[ntk.constId] = v++;
      }
      for (int pid : ntk.pis) baseVar[pid] = v++;
      for (int nid : ntk.topoAnds) baseVar[nid] = v++;
      nBaseVars = v;

      pBaseSat = cadical_solver_new();
      cadical_solver_setnvars(pBaseSat, nBaseVars);
      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax &&
          baseVar[ntk.constId] >= 0) {
        CadicalAddConst(pBaseSat, baseVar[ntk.constId], 0);
      }
      for (int nid : ntk.topoAnds) {
        CadicalAddAnd(pBaseSat, baseVar[nid], baseVar[ntk.fanin0[nid]],
                      baseVar[ntk.fanin1[nid]], ntk.compl0[nid],
                      ntk.compl1[nid]);
      }
    }
    return pBaseSat;
  }

  std::vector<uint32_t> ComputeFlex(Scratch& sc, const MaxInsideSet& ms) {
    int n = static_cast<int>(ms.leaves.size());
    int m = static_cast<int>(ms.vReq.size());
    int nU = 1 << n;
    int nC = 1 << m;
    uint32_t fullMask = (nC == 32) ? 0xFFFFFFFFu : ((1u << nC) - 1u);

    // 1. Compute TFO(R) and affected PO drivers.
    int sTfo = sc.NextStamp();
    std::vector<int> tfoQueue;
    std::vector<int> tfoList;  // TFO(R) \ R in topological order
    for (int rId : ms.vReq) {
      sc.mark[rId] = sTfo;
      tfoQueue.push_back(rId);
    }
    for (size_t qi = 0; qi < tfoQueue.size(); ++qi) {
      int w = tfoQueue[qi];
      for (int y : ntk.andFanouts[w]) {
        if (sc.mark[y] != sTfo) {
          sc.mark[y] = sTfo;
          tfoQueue.push_back(y);
          tfoList.push_back(y);
        }
      }
    }
    std::sort(tfoList.begin(), tfoList.end(), [&](int a, int b) {
      return ntk.topoRank[a] < ntk.topoRank[b];
    });

    std::vector<int> affPoDrivers;
    for (const auto& po : ntk.pos) {
      if (sc.mark[po.driverId] == sTfo) {
        affPoDrivers.push_back(po.driverId);
      }
    }
    std::sort(affPoDrivers.begin(), affPoDrivers.end());
    affPoDrivers.erase(std::unique(affPoDrivers.begin(), affPoDrivers.end()),
                       affPoDrivers.end());

    if (affPoDrivers.empty()) {
      return std::vector<uint32_t>(nU, fullMask);
    }

    // 2. Original cut truth vector cStar[u] via 64-bit sim on C.
    std::vector<uint64_t> simCut(ntk.nObjMax, 0);
    if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
      simCut[ntk.constId] = ~0ULL;
    }
    for (int j = 0; j < n; ++j) {
      uint64_t pat = 0;
      for (int idx = 0; idx < nU; ++idx) {
        if ((idx >> (n - 1 - j)) & 1) pat |= (1ULL << idx);
      }
      simCut[ms.leaves[j]] = pat;
    }
    std::vector<int> insideTopo = ms.inside;
    std::sort(insideTopo.begin(), insideTopo.end(), [&](int a, int b) {
      return ntk.topoRank[a] < ntk.topoRank[b];
    });
    for (int w : insideTopo) {
      if (!ntk.isAnd[w]) continue;
      uint64_t v0 = simCut[ntk.fanin0[w]];
      if (ntk.compl0[w]) v0 = ~v0;
      uint64_t v1 = simCut[ntk.fanin1[w]];
      if (ntk.compl1[w]) v1 = ~v1;
      simCut[w] = v0 & v1;
    }

    std::vector<int> cStar(nU, 0);
    std::vector<uint32_t> allowedR(nU, 0);
    std::vector<uint32_t> candMask(nU, 0);
    std::vector<uint8_t> observed(nU, 0);
    uint32_t anyCandMask = 0;
    for (int u = 0; u < nU; ++u) {
      int cVal = 0;
      for (int j = 0; j < m; ++j) {
        int bit = static_cast<int>((simCut[ms.vReq[j]] >> u) & 1ULL);
        cVal |= (bit << (m - 1 - j));
      }
      cStar[u] = cVal;
      allowedR[u] = (1u << cVal);
      candMask[u] = fullMask & ~(1u << cVal);
      anyCandMask |= candMask[u];
    }

    // 3. Stage 0: Adaptive Hot-Pattern Pool (newest first) + Static 64 Words.
    {
      uint8_t uOfBit[64];

      auto runSimWordHot = [&](const std::vector<uint64_t>& wVec) {
        uint32_t wordCandUnion = 0;
        for (int b = 0; b < 64; ++b) {
          int u = 0;
          for (int j = 0; j < n; ++j) {
            int bit = static_cast<int>((wVec[ms.leaves[j]] >> b) & 1ULL);
            u = (u << 1) | bit;
          }
          uOfBit[b] = static_cast<uint8_t>(u);
          observed[u] = 1;
          wordCandUnion |= candMask[u];
        }
        if (wordCandUnion == 0) return;

        for (int c = 0; c < nC; ++c) {
          if (!((wordCandUnion >> c) & 1u)) continue;

          for (int j = 0; j < m; ++j) {
            int rId = ms.vReq[j];
            uint64_t cMask64 = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
            diffSim[rId] = wVec[rId] ^ cMask64;
          }
          for (int w : tfoList) {
            int f0 = ntk.fanin0[w];
            int f1 = ntk.fanin1[w];
            uint64_t d0 = (sc.mark[f0] == sTfo) ? diffSim[f0] : 0ULL;
            uint64_t d1 = (sc.mark[f1] == sTfo) ? diffSim[f1] : 0ULL;
            if ((d0 | d1) == 0ULL) {
              diffSim[w] = 0ULL;
              continue;
            }
            uint64_t x0 = (wVec[f0] ^ d0) ^ (ntk.compl0[w] ? ~0ULL : 0ULL);
            uint64_t x1 = (wVec[f1] ^ d1) ^ (ntk.compl1[w] ? ~0ULL : 0ULL);
            diffSim[w] = wVec[w] ^ (x0 & x1);
          }
          uint64_t diffBits = 0;
          for (int d : affPoDrivers) diffBits |= diffSim[d];
          while (diffBits) {
            int b = __builtin_ctzll(diffBits);
            diffBits &= (diffBits - 1);
            candMask[uOfBit[b]] &= ~(1u << c);
          }
        }
        anyCandMask = 0;
        for (int u = 0; u < nU; ++u) anyCandMask |= candMask[u];
      };

      for (int hi = static_cast<int>(hotSim.size()) - 1;
           hi >= 0 && anyCandMask != 0; --hi) {
        runSimWordHot(hotSim[hi]);
      }

      for (int word = 0; word < kStaticWords && anyCandMask != 0; ++word) {
        uint32_t wordCandUnion = 0;
        for (int b = 0; b < 64; ++b) {
          int u = 0;
          for (int j = 0; j < n; ++j) {
            int bit = static_cast<int>(
                (origSim[static_cast<size_t>(ms.leaves[j]) * kStaticWords +
                         word] >>
                 b) &
                1ULL);
            u = (u << 1) | bit;
          }
          uOfBit[b] = static_cast<uint8_t>(u);
          observed[u] = 1;
          wordCandUnion |= candMask[u];
        }
        if (wordCandUnion == 0) continue;

        for (int c = 0; c < nC; ++c) {
          if (!((wordCandUnion >> c) & 1u)) continue;

          for (int j = 0; j < m; ++j) {
            int rId = ms.vReq[j];
            uint64_t cMask64 = ((c >> (m - 1 - j)) & 1) ? ~0ULL : 0ULL;
            diffSim[rId] =
                origSim[static_cast<size_t>(rId) * kStaticWords + word] ^
                cMask64;
          }

          for (int w : tfoList) {
            int f0 = ntk.fanin0[w];
            int f1 = ntk.fanin1[w];
            uint64_t d0 = (sc.mark[f0] == sTfo) ? diffSim[f0] : 0ULL;
            uint64_t d1 = (sc.mark[f1] == sTfo) ? diffSim[f1] : 0ULL;
            if ((d0 | d1) == 0ULL) {
              diffSim[w] = 0ULL;
              continue;
            }
            uint64_t x0 =
                (origSim[static_cast<size_t>(f0) * kStaticWords + word] ^ d0) ^
                (ntk.compl0[w] ? ~0ULL : 0ULL);
            uint64_t x1 =
                (origSim[static_cast<size_t>(f1) * kStaticWords + word] ^ d1) ^
                (ntk.compl1[w] ? ~0ULL : 0ULL);
            diffSim[w] =
                origSim[static_cast<size_t>(w) * kStaticWords + word] ^
                (x0 & x1);
          }

          uint64_t diffBits = 0;
          for (int d : affPoDrivers) diffBits |= diffSim[d];
          while (diffBits) {
            int b = __builtin_ctzll(diffBits);
            diffBits &= (diffBits - 1);
            candMask[uOfBit[b]] &= ~(1u << c);
          }
        }

        anyCandMask = 0;
        for (int u = 0; u < nU; ++u) anyCandMask |= candMask[u];
      }
    }
    if (anyCandMask == 0) {
      return allowedR;
    }

    // 4. Stage 1: Theorem K — Dual-Output Cec_ManVerify on Tiny TFO(R)-only GIA
    // + S_diff support reduction.
    std::vector<int> sideInputs;
    for (int w : tfoList) {
      int f0 = ntk.fanin0[w];
      if (sc.mark[f0] != sTfo && f0 != ntk.constId) sideInputs.push_back(f0);
      int f1 = ntk.fanin1[w];
      if (sc.mark[f1] != sTfo && f1 != ntk.constId) sideInputs.push_back(f1);
    }
    std::sort(sideInputs.begin(), sideInputs.end());
    sideInputs.erase(std::unique(sideInputs.begin(), sideInputs.end()),
                     sideInputs.end());
    int nSide = static_cast<int>(sideInputs.size());
    for (int i = 0; i < nSide; ++i) sc.localIdx[sideInputs[i]] = i;

    std::vector<uint8_t> pairNeeded(nC * nC, 0);
    for (int u = 0; u < nU; ++u) {
      uint32_t cm = candMask[u];
      if (cm == 0) continue;
      int cA = cStar[u];
      while (cm) {
        int cB = __builtin_ctz(cm);
        cm &= (cm - 1);
        pairNeeded[cA * nC + cB] = 1;
      }
    }

    std::vector<Gia_Man_t*> tfoCleanCache(nC * nC, nullptr);
    std::vector<std::vector<int>> pairSDiff(nC * nC);
    std::vector<uint8_t> survivingPoFlag(affPoDrivers.size(), 0);
    std::vector<int> lA(ntk.nObjMax, 0);
    std::vector<int> lB(ntk.nObjMax, 0);

    auto cleanupTfoCache = [&]() {
      for (Gia_Man_t* g : tfoCleanCache) {
        if (g) Gia_ManStop(g);
      }
      for (int s : sideInputs) sc.localIdx[s] = -1;
    };

    for (int cA = 0; cA < nC; ++cA) {
      for (int cB = 0; cB < nC; ++cB) {
        int pk = cA * nC + cB;
        if (!pairNeeded[pk]) continue;

        Gia_Man_t* pTfo = Gia_ManStart(
            nSide + 2 * static_cast<int>(tfoList.size()) +
            2 * static_cast<int>(affPoDrivers.size()) + 16);
        Gia_ManHashStart(pTfo);

        if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
          lA[ntk.constId] = Gia_ManConst1Lit();
          lB[ntk.constId] = Gia_ManConst1Lit();
        }
        for (int s : sideInputs) {
          int lPi = Gia_ManAppendCi(pTfo);
          lA[s] = lPi;
          lB[s] = lPi;
        }
        for (int j = 0; j < m; ++j) {
          int rId = ms.vReq[j];
          lA[rId] = ((cA >> (m - 1 - j)) & 1) ? Gia_ManConst1Lit() : 0;
          lB[rId] = ((cB >> (m - 1 - j)) & 1) ? Gia_ManConst1Lit() : 0;
        }
        for (int w : tfoList) {
          int f0 = ntk.fanin0[w];
          int f1 = ntk.fanin1[w];
          lA[w] = Gia_ManHashAnd(pTfo, Abc_LitNotCond(lA[f0], ntk.compl0[w]),
                                 Abc_LitNotCond(lA[f1], ntk.compl1[w]));
          lB[w] = Gia_ManHashAnd(pTfo, Abc_LitNotCond(lB[f0], ntk.compl0[w]),
                                 Abc_LitNotCond(lB[f1], ntk.compl1[w]));
        }

        int diffLit = 0;
        std::vector<uint8_t> poDiffHere(affPoDrivers.size(), 0);
        for (size_t di = 0; di < affPoDrivers.size(); ++di) {
          int d = affPoDrivers[di];
          if (lA[d] == lB[d]) continue;
          poDiffHere[di] = 1;
          int xLit = Gia_ManHashXor(pTfo, lA[d], lB[d]);
          diffLit = Gia_ManHashOr(pTfo, diffLit, xLit);
        }
        Gia_ManHashStop(pTfo);

        if (diffLit == 0) {
          for (int u = 0; u < nU; ++u) {
            if (cStar[u] == cA && ((candMask[u] >> cB) & 1u)) {
              allowedR[u] |= (1u << cB);
              candMask[u] &= ~(1u << cB);
            }
          }
          Gia_ManStop(pTfo);
          continue;
        }

        // Build dual-output tiny TFO(R)-only GIA for Cec_ManVerify before
        // consuming pTfo (only when tfoList <= 4000).
        bool locallyEquiv = false;
        if (tfoList.size() <= 4000) {
          Gia_Man_t* pTfoDual = Gia_ManStart(
              nSide + 2 * static_cast<int>(tfoList.size()) +
              2 * static_cast<int>(affPoDrivers.size()) + 16);
          Gia_ManHashStart(pTfoDual);
          std::vector<int> dA(ntk.nObjMax, 0), dB(ntk.nObjMax, 0);
          if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
            dA[ntk.constId] = Gia_ManConst1Lit();
            dB[ntk.constId] = Gia_ManConst1Lit();
          }
          for (int s : sideInputs) {
            int lPi = Gia_ManAppendCi(pTfoDual);
            dA[s] = lPi;
            dB[s] = lPi;
          }
          for (int j = 0; j < m; ++j) {
            int rId = ms.vReq[j];
            dA[rId] = ((cA >> (m - 1 - j)) & 1) ? Gia_ManConst1Lit() : 0;
            dB[rId] = ((cB >> (m - 1 - j)) & 1) ? Gia_ManConst1Lit() : 0;
          }
          for (int w : tfoList) {
            int f0 = ntk.fanin0[w];
            int f1 = ntk.fanin1[w];
            dA[w] =
                Gia_ManHashAnd(pTfoDual, Abc_LitNotCond(dA[f0], ntk.compl0[w]),
                               Abc_LitNotCond(dA[f1], ntk.compl1[w]));
            dB[w] =
                Gia_ManHashAnd(pTfoDual, Abc_LitNotCond(dB[f0], ntk.compl0[w]),
                               Abc_LitNotCond(dB[f1], ntk.compl1[w]));
          }
          for (size_t di = 0; di < affPoDrivers.size(); ++di) {
            int d = affPoDrivers[di];
            if (dA[d] == dB[d]) continue;
            Gia_ManAppendCo(pTfoDual, dA[d]);
            Gia_ManAppendCo(pTfoDual, dB[d]);
          }
          Gia_ManHashStop(pTfoDual);
          if (Gia_ManCoNum(pTfoDual) == 0) {
            locallyEquiv = true;
          } else {
            Cec_ParCec_t pars;
            Cec_ManCecSetDefaultParams(&pars);
            pars.fSilent = 1;
            pars.nBTLimit = 100;
            pars.TimeLimit = 1;
            int cecRet = Cec_ManVerify(pTfoDual, &pars);
            if (cecRet == 1) locallyEquiv = true;
          }
          Gia_ManStop(pTfoDual);
        }

        if (locallyEquiv) {
          for (int u = 0; u < nU; ++u) {
            if (cStar[u] == cA && ((candMask[u] >> cB) & 1u)) {
              allowedR[u] |= (1u << cB);
              candMask[u] &= ~(1u << cB);
            }
          }
          Gia_ManStop(pTfo);
          continue;
        }

        Gia_ManAppendCo(pTfo, diffLit);
        Gia_Man_t* pClean = Gia_ManCleanup(pTfo);
        Gia_ManStop(pTfo);

        int nCleanObjs = Gia_ManObjNum(pClean);
        std::vector<uint8_t> usedObj(nCleanObjs, 0);
        {
          Gia_Obj_t* pCo = Gia_ManCo(pClean, 0);
          usedObj[Gia_ObjFaninId0p(pClean, pCo)] = 1;
          Gia_Obj_t* pObj;
          int objId;
          Gia_ManForEachAnd(pClean, pObj, objId) {
            usedObj[Gia_ObjFaninId0(pObj, objId)] = 1;
            usedObj[Gia_ObjFaninId1(pObj, objId)] = 1;
          }
        }
        std::vector<int> sDiff;
        for (int ci = 0; ci < nSide; ++ci) {
          int ciObjId = Gia_ManCiIdToId(pClean, ci);
          if (usedObj[ciObjId]) sDiff.push_back(sideInputs[ci]);
        }

        // Fallback quick local CaDiCaL when tfoList > 4000 and pClean <= 8000.
        if (tfoList.size() > 4000 && Gia_ManAndNum(pClean) <= 8000) {
          cadical_solver* pLoc = cadical_solver_new();
          cadical_solver_setnvars(pLoc, nCleanObjs);
          CadicalAddConst(pLoc, 0, 1);
          Gia_Obj_t* pObj;
          int objId;
          Gia_ManForEachAnd(pClean, pObj, objId) {
            CadicalAddAnd(pLoc, objId, Gia_ObjFaninId0(pObj, objId),
                          Gia_ObjFaninId1(pObj, objId), Gia_ObjFaninC0(pObj),
                          Gia_ObjFaninC1(pObj));
          }
          Gia_Obj_t* pCo = Gia_ManCo(pClean, 0);
          CadicalAddConst(pLoc, Gia_ObjFaninId0p(pClean, pCo),
                          Gia_ObjFaninC0(pCo));
          int st = cadical_solver_solve(pLoc, nullptr, nullptr, 1000, 0, 0, 0);
          cadical_solver_delete(pLoc);
          if (st == -1) {
            for (int u = 0; u < nU; ++u) {
              if (cStar[u] == cA && ((candMask[u] >> cB) & 1u)) {
                allowedR[u] |= (1u << cB);
                candMask[u] &= ~(1u << cB);
              }
            }
            Gia_ManStop(pClean);
            continue;
          }
        }

        for (size_t di = 0; di < affPoDrivers.size(); ++di) {
          if (poDiffHere[di]) survivingPoFlag[di] = 1;
        }
        tfoCleanCache[pk] = pClean;
        pairSDiff[pk] = std::move(sDiff);
      }
    }

    anyCandMask = 0;
    for (int u = 0; u < nU; ++u) anyCandMask |= candMask[u];
    if (anyCandMask == 0) {
      cleanupTfoCache();
      return allowedR;
    }

    std::vector<int> survivingPoDrivers;
    for (size_t di = 0; di < affPoDrivers.size(); ++di) {
      if (survivingPoFlag[di]) survivingPoDrivers.push_back(affPoDrivers[di]);
    }
    if (survivingPoDrivers.empty()) {
      cleanupTfoCache();
      return std::vector<uint32_t>(nU, fullMask);
    }

    // 5. Compute needed backward cone TFI(U union survivingPoDrivers).
    int sNeed = sc.NextStamp2();
    std::vector<int> stack;
    for (int uId : ms.leaves) {
      if (sc.mark2[uId] != sNeed) {
        sc.mark2[uId] = sNeed;
        stack.push_back(uId);
      }
    }
    for (int dId : survivingPoDrivers) {
      if (sc.mark2[dId] != sNeed) {
        sc.mark2[dId] = sNeed;
        stack.push_back(dId);
      }
    }
    std::vector<int> neededPis;
    std::vector<int> neededAnds;
    while (!stack.empty()) {
      int w = stack.back();
      stack.pop_back();
      if (ntk.isPi[w]) {
        neededPis.push_back(w);
      } else if (ntk.isAnd[w]) {
        neededAnds.push_back(w);
        int f0 = ntk.fanin0[w];
        if (sc.mark2[f0] != sNeed) {
          sc.mark2[f0] = sNeed;
          stack.push_back(f0);
        }
        int f1 = ntk.fanin1[w];
        if (sc.mark2[f1] != sNeed) {
          sc.mark2[f1] = sNeed;
          stack.push_back(f1);
        }
      }
    }
    std::sort(neededPis.begin(), neededPis.end());
    std::sort(neededAnds.begin(), neededAnds.end(), [&](int a, int b) {
      return ntk.topoRank[a] < ntk.topoRank[b];
    });

    std::vector<int> rootIdxMap(ntk.nObjMax, -1);
    for (int j = 0; j < m; ++j) rootIdxMap[ms.vReq[j]] = j;

    std::vector<int> tfoNeededAnds;
    for (int w : neededAnds) {
      if (sc.mark[w] == sTfo && rootIdxMap[w] == -1) {
        tfoNeededAnds.push_back(w);
      }
    }

    std::vector<uint8_t> simC1(ntk.nObjMax, 0);
    std::vector<uint16_t> simC2(ntk.nObjMax, 0);
    if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
      simC1[ntk.constId] = 1;
      simC2[ntk.constId] = static_cast<uint16_t>(fullMask);
    }
    std::vector<uint16_t> pPat16(m, 0);
    for (int j = 0; j < m; ++j) {
      uint16_t pat = 0;
      for (int c = 0; c < nC; ++c) {
        if ((c >> (m - 1 - j)) & 1) pat |= static_cast<uint16_t>(1u << c);
      }
      pPat16[j] = pat;
    }

    std::vector<uint8_t> piValsFull(neededPis.size(), 0);
    auto elimFromFullPiVals = [&](int expectedU) {
      for (size_t i = 0; i < neededPis.size(); ++i) {
        int pid = neededPis[i];
        uint8_t val = piValsFull[i];
        simC1[pid] = val;
        simC2[pid] = val ? static_cast<uint16_t>(fullMask) : 0;
      }
      for (int w : neededAnds) {
        uint8_t v0 = simC1[ntk.fanin0[w]] ^ ntk.compl0[w];
        uint8_t v1 = simC1[ntk.fanin1[w]] ^ ntk.compl1[w];
        uint8_t res = v0 & v1;
        simC1[w] = res;
        if (sc.mark[w] != sTfo) {
          simC2[w] = res ? static_cast<uint16_t>(fullMask) : 0;
        }
      }
      for (int j = 0; j < m; ++j) {
        simC2[ms.vReq[j]] = pPat16[j];
      }
      for (int w : tfoNeededAnds) {
        uint16_t v0 = simC2[ntk.fanin0[w]];
        if (ntk.compl0[w]) v0 = static_cast<uint16_t>(~v0);
        uint16_t v1 = simC2[ntk.fanin1[w]];
        if (ntk.compl1[w]) v1 = static_cast<uint16_t>(~v1);
        simC2[w] = v0 & v1;
      }
      uint16_t diffMask = 0;
      for (int d : survivingPoDrivers) {
        uint16_t d1 = simC1[d] ? static_cast<uint16_t>(fullMask) : 0;
        diffMask |= (d1 ^ simC2[d]);
      }
      diffMask &= static_cast<uint16_t>(fullMask);
      candMask[expectedU] &= ~static_cast<uint32_t>(diffMask);
    };

    auto elimFromCadical = [&](cadical_solver* pS,
                               const std::vector<int>& piVarIds,
                               int expectedU) {
      for (size_t i = 0; i < neededPis.size(); ++i) {
        piValsFull[i] =
            (piVarIds[i] >= 0)
                ? static_cast<uint8_t>(
                      cadical_solver_get_var_value(pS, piVarIds[i]))
                : 0;
      }
      elimFromFullPiVals(expectedU);
    };

    // 6. Stage 2 (Tier 1): Reachability / SDC check on persistent pBaseSat.
    {
      bool hasUnobserved = false;
      for (int u = 0; u < nU; ++u) {
        if (candMask[u] != 0 && !observed[u]) {
          hasUnobserved = true;
          break;
        }
      }
      if (hasUnobserved) {
        cadical_solver* pBase = EnsureBaseSat();
        std::vector<int> basePiVars(neededPis.size());
        for (size_t i = 0; i < neededPis.size(); ++i) {
          basePiVars[i] = baseVar[neededPis[i]];
        }
        std::vector<int> uAssumps(n);
        for (int u = 0; u < nU; ++u) {
          if (candMask[u] == 0 || observed[u]) continue;
          for (int j = 0; j < n; ++j) {
            int bit = (u >> (n - 1 - j)) & 1;
            uAssumps[j] = Abc_Var2Lit(baseVar[ms.leaves[j]], !bit);
          }
          int status = cadical_solver_solve(
              pBase, uAssumps.data(), uAssumps.data() + uAssumps.size(), 0, 0,
              0, 0);
          if (status == -1) {
            allowedR[u] = fullMask;
            candMask[u] = 0;
          } else if (status == 1) {
            observed[u] = 1;
            elimFromCadical(pBase, basePiVars, u);
            AddHotWitness(neededPis, piValsFull);
          }
        }
      }
    }

    anyCandMask = 0;
    for (int u = 0; u < nU; ++u) anyCandMask |= candMask[u];
    if (anyCandMask == 0) {
      cleanupTfoCache();
      return allowedR;
    }

    // 7. Stage 3A (Tier 2): 4-LUT Cnf_Derive + CaDiCaL (large cones) or direct
    // Tseitin CaDiCaL (small cones), confLimit = 4000.
    cadical_solver* pSat = cadical_solver_new();
    std::vector<int> piVars(neededPis.size(), -1);
    std::vector<int> pVars(m, -1);
    std::vector<int> uVars(n, -1);
    int muVar = -1;

    if (neededAnds.size() > 4000) {
      int nX = static_cast<int>(neededPis.size());
      Gia_Man_t* pMiter = Gia_ManStart(
          nX + m + static_cast<int>(neededAnds.size()) +
          static_cast<int>(tfoNeededAnds.size()) +
          2 * static_cast<int>(survivingPoDrivers.size()) + n + 32);
      Gia_ManHashStart(pMiter);
      std::vector<int> litC(ntk.nObjMax, 0);
      std::vector<int> litC2(ntk.nObjMax, 0);
      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
        litC[ntk.constId] = Gia_ManConst1Lit();
        litC2[ntk.constId] = Gia_ManConst1Lit();
      }
      for (int pid : neededPis) {
        int lPi = Gia_ManAppendCi(pMiter);
        litC[pid] = lPi;
        litC2[pid] = lPi;
      }
      std::vector<int> pLits(m);
      for (int j = 0; j < m; ++j) {
        pLits[j] = Gia_ManAppendCi(pMiter);
      }
      for (int w : neededAnds) {
        int f0 = ntk.fanin0[w];
        int f1 = ntk.fanin1[w];
        litC[w] = Gia_ManHashAnd(pMiter, Abc_LitNotCond(litC[f0], ntk.compl0[w]),
                                 Abc_LitNotCond(litC[f1], ntk.compl1[w]));
        int rj = rootIdxMap[w];
        if (rj >= 0) {
          litC2[w] = pLits[rj];
        } else if (sc.mark[w] != sTfo) {
          litC2[w] = litC[w];
        } else {
          litC2[w] =
              Gia_ManHashAnd(pMiter, Abc_LitNotCond(litC2[f0], ntk.compl0[w]),
                             Abc_LitNotCond(litC2[f1], ntk.compl1[w]));
        }
      }
      int litMu = 0;
      for (int d : survivingPoDrivers) {
        if (litC[d] == litC2[d]) continue;
        int xLit = Gia_ManHashXor(pMiter, litC[d], litC2[d]);
        litMu = Gia_ManHashOr(pMiter, litMu, xLit);
      }
      Gia_ManHashStop(pMiter);

      if (litMu == 0) {
        Gia_ManStop(pMiter);
        cadical_solver_delete(pSat);
        cleanupTfoCache();
        return std::vector<uint32_t>(nU, fullMask);
      }

      for (int j = 0; j < n; ++j) {
        Gia_ManAppendCo(pMiter, litC[ms.leaves[j]]);
      }
      Gia_ManAppendCo(pMiter, litMu);

      Gia_Man_t* pMiterClean = Gia_ManCleanup(pMiter);
      Gia_ManStop(pMiter);
      Aig_Man_t* pAig = Gia_ManToAig(pMiterClean, 0);
      Gia_ManStop(pMiterClean);

      Cnf_Dat_t* pCnf = Cnf_Derive(pAig, n + 1);
      cadical_solver_setnvars(pSat, pCnf->nVars);
      {
        int i, *pBeg, *pEnd;
        Cnf_CnfForClause(pCnf, pBeg, pEnd, i) {
          if (!cadical_solver_addclause(pSat, pBeg, pEnd)) break;
        }
      }
      for (int i = 0; i < nX; ++i) {
        piVars[i] = pCnf->pVarNums[Aig_ManCi(pAig, i)->Id];
      }
      for (int j = 0; j < m; ++j) {
        pVars[j] = pCnf->pVarNums[Aig_ManCi(pAig, nX + j)->Id];
      }
      for (int j = 0; j < n; ++j) {
        uVars[j] = pCnf->pVarNums[Aig_ManCo(pAig, j)->Id];
      }
      muVar = pCnf->pVarNums[Aig_ManCo(pAig, n)->Id];
      Cnf_DataFree(pCnf);
      Aig_ManStop(pAig);
    } else {
      std::vector<int> cVarMap(ntk.nObjMax, -1);
      int nv = 0;
      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
        cVarMap[ntk.constId] = nv++;
      }
      for (size_t i = 0; i < neededPis.size(); ++i) {
        int pid = neededPis[i];
        cVarMap[pid] = nv++;
        piVars[i] = cVarMap[pid];
      }
      for (int w : neededAnds) cVarMap[w] = nv++;
      for (int j = 0; j < m; ++j) pVars[j] = nv++;

      std::vector<int> c2Var(ntk.nObjMax, -1);
      for (int j = 0; j < m; ++j) c2Var[ms.vReq[j]] = pVars[j];
      for (int w : tfoNeededAnds) c2Var[w] = nv++;

      std::vector<int> xorVars(survivingPoDrivers.size());
      for (size_t i = 0; i < survivingPoDrivers.size(); ++i) {
        xorVars[i] = nv++;
      }
      muVar = (xorVars.size() == 1) ? xorVars[0] : nv++;

      cadical_solver_setnvars(pSat, nv);

      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
        CadicalAddConst(pSat, cVarMap[ntk.constId], 0);
      }
      for (int w : neededAnds) {
        CadicalAddAnd(pSat, cVarMap[w], cVarMap[ntk.fanin0[w]],
                      cVarMap[ntk.fanin1[w]], ntk.compl0[w], ntk.compl1[w]);
      }
      for (int w : tfoNeededAnds) {
        int f0 = ntk.fanin0[w];
        int f1 = ntk.fanin1[w];
        int vf0 = (sc.mark[f0] == sTfo) ? c2Var[f0] : cVarMap[f0];
        int vf1 = (sc.mark[f1] == sTfo) ? c2Var[f1] : cVarMap[f1];
        CadicalAddAnd(pSat, c2Var[w], vf0, vf1, ntk.compl0[w], ntk.compl1[w]);
      }
      for (size_t i = 0; i < survivingPoDrivers.size(); ++i) {
        int d = survivingPoDrivers[i];
        CadicalAddXor(pSat, xorVars[i], cVarMap[d], c2Var[d]);
      }
      if (xorVars.size() > 1) {
        int bin[2];
        std::vector<int> big;
        big.reserve(xorVars.size() + 1);
        for (int xv : xorVars) {
          bin[0] = Abc_Var2Lit(xv, 1);
          bin[1] = Abc_Var2Lit(muVar, 0);
          cadical_solver_addclause(pSat, bin, bin + 2);
          big.push_back(Abc_Var2Lit(xv, 0));
        }
        big.push_back(Abc_Var2Lit(muVar, 1));
        cadical_solver_addclause(pSat, big.data(), big.data() + big.size());
      }
      for (int j = 0; j < n; ++j) uVars[j] = cVarMap[ms.leaves[j]];
    }

    // 8. Stage 3B (Tier 3): Theorem-K pTfoClean + Cnf_Derive(0) + Level-0 CaDiCaL.
    std::vector<int> fullPiPos(ntk.nObjMax, -1);
    for (size_t i = 0; i < neededPis.size(); ++i) {
      fullPiPos[neededPis[i]] = static_cast<int>(i);
    }
    std::vector<int> litOrig(ntk.nObjMax, 0);

    auto solveHardPair = [&](int u, int c) {
      int pk = cStar[u] * nC + c;
      Gia_Man_t* pTfoClean = tfoCleanCache[pk];
      const std::vector<int>& sDiff = pairSDiff[pk];

      int sSub = sc.NextStamp2();
      std::vector<int> subStack;
      for (int uId : ms.leaves) {
        if (sc.mark2[uId] != sSub) {
          sc.mark2[uId] = sSub;
          subStack.push_back(uId);
        }
      }
      for (int sId : sDiff) {
        if (sc.mark2[sId] != sSub) {
          sc.mark2[sId] = sSub;
          subStack.push_back(sId);
        }
      }
      std::vector<int> subPis;
      std::vector<int> subAnds;
      while (!subStack.empty()) {
        int w = subStack.back();
        subStack.pop_back();
        if (ntk.isPi[w]) {
          subPis.push_back(w);
        } else if (ntk.isAnd[w]) {
          subAnds.push_back(w);
          int f0 = ntk.fanin0[w];
          if (sc.mark2[f0] != sSub) {
            sc.mark2[f0] = sSub;
            subStack.push_back(f0);
          }
          int f1 = ntk.fanin1[w];
          if (sc.mark2[f1] != sSub) {
            sc.mark2[f1] = sSub;
            subStack.push_back(f1);
          }
        }
      }
      std::sort(subPis.begin(), subPis.end());
      std::sort(subAnds.begin(), subAnds.end(), [&](int a, int b) {
        return ntk.topoRank[a] < ntk.topoRank[b];
      });

      int estObjs = static_cast<int>(subPis.size() + subAnds.size() +
                                     Gia_ManAndNum(pTfoClean) + n + 32);
      Gia_Man_t* pGia = Gia_ManStart(estObjs);
      Gia_ManHashStart(pGia);

      if (ntk.constId >= 0 && ntk.constId < ntk.nObjMax) {
        litOrig[ntk.constId] = Gia_ManConst1Lit();
      }
      for (int pid : subPis) {
        litOrig[pid] = Gia_ManAppendCi(pGia);
      }
      for (int w : subAnds) {
        int f0 = ntk.fanin0[w];
        int f1 = ntk.fanin1[w];
        litOrig[w] =
            Gia_ManHashAnd(pGia, Abc_LitNotCond(litOrig[f0], ntk.compl0[w]),
                           Abc_LitNotCond(litOrig[f1], ntk.compl1[w]));
      }

      int litCondU = Gia_ManConst1Lit();
      for (int j = 0; j < n; ++j) {
        int bit = (u >> (n - 1 - j)) & 1;
        litCondU = Gia_ManHashAnd(
            pGia, litCondU, Abc_LitNotCond(litOrig[ms.leaves[j]], !bit));
      }

      std::vector<int> tfoMap(Gia_ManObjNum(pTfoClean), 0);
      tfoMap[0] = 0;
      for (int sId : sDiff) {
        int ciIdx = sc.localIdx[sId];
        tfoMap[Gia_ManCiIdToId(pTfoClean, ciIdx)] = litOrig[sId];
      }
      {
        Gia_Obj_t* pObj;
        int objId;
        Gia_ManForEachAnd(pTfoClean, pObj, objId) {
          int l0 = Abc_LitNotCond(tfoMap[Gia_ObjFaninId0(pObj, objId)],
                                  Gia_ObjFaninC0(pObj));
          int l1 = Abc_LitNotCond(tfoMap[Gia_ObjFaninId1(pObj, objId)],
                                  Gia_ObjFaninC1(pObj));
          tfoMap[objId] = Gia_ManHashAnd(pGia, l0, l1);
        }
      }
      Gia_Obj_t* pTfoCo = Gia_ManCo(pTfoClean, 0);
      int litDiff = Abc_LitNotCond(
          tfoMap[Gia_ObjFaninId0p(pTfoClean, pTfoCo)], Gia_ObjFaninC0(pTfoCo));
      int litOut = Gia_ManHashAnd(pGia, litCondU, litDiff);
      Gia_ManAppendCo(pGia, litOut);
      Gia_ManHashStop(pGia);

      if (litOut == 0) {
        Gia_ManStop(pGia);
        allowedR[u] |= (1u << c);
        candMask[u] &= ~(1u << c);
        return;
      }

      Gia_Man_t* pClean = Gia_ManCleanup(pGia);
      Gia_ManStop(pGia);

      Aig_Man_t* pAig = Gia_ManToAig(pClean, 0);
      Cnf_Dat_t* pCnf = Cnf_Derive(pAig, 0);

      cadical_solver* pLvl0 = cadical_solver_new();
      cadical_solver_setnvars(pLvl0, pCnf->nVars);
      bool okClauses = true;
      {
        int i, *pBeg, *pEnd;
        Cnf_CnfForClause(pCnf, pBeg, pEnd, i) {
          if (!cadical_solver_addclause(pLvl0, pBeg, pEnd)) {
            okClauses = false;
            break;
          }
        }
      }

      int lStatus = -1;
      if (okClauses) {
        lStatus = cadical_solver_solve(pLvl0, nullptr, nullptr, 0, 0, 0, 0);
      }
      if (lStatus == -1) {
        allowedR[u] |= (1u << c);
        candMask[u] &= ~(1u << c);
      } else {
        if (lStatus == 1) {
          std::fill(piValsFull.begin(), piValsFull.end(), 0);
          std::vector<uint8_t> subPiVals(subPis.size(), 0);
          for (size_t i = 0; i < subPis.size(); ++i) {
            int var = pCnf->pVarNums[Aig_ManCi(pAig, static_cast<int>(i))->Id];
            uint8_t val =
                (var >= 0)
                    ? static_cast<uint8_t>(
                          cadical_solver_get_var_value(pLvl0, var))
                    : 0;
            subPiVals[i] = val;
            int pos = fullPiPos[subPis[i]];
            if (pos >= 0) piValsFull[pos] = val;
          }
          elimFromFullPiVals(u);
          AddHotWitness(subPis, subPiVals);
        }
        candMask[u] &= ~(1u << c);
      }

      cadical_solver_delete(pLvl0);
      Cnf_DataFree(pCnf);
      Aig_ManStop(pAig);
      Gia_ManStop(pClean);
    };

    const ABC_INT64_T confLimit = 4000;
    std::vector<int> assumps;
    assumps.reserve(n + m + 1);
    int muLit = Abc_Var2Lit(muVar, 0);

    for (int u = 0; u < nU; ++u) {
      if (candMask[u] == 0) continue;

      assumps.clear();
      for (int j = 0; j < n; ++j) {
        if (uVars[j] >= 0) {
          int bit = (u >> (n - 1 - j)) & 1;
          assumps.push_back(Abc_Var2Lit(uVars[j], !bit));
        }
      }
      int baseAssumpLen = static_cast<int>(assumps.size());

      if (candMask[u] == (fullMask & ~(1u << cStar[u]))) {
        assumps.push_back(muLit);
        int status = cadical_solver_solve(
            pSat, assumps.data(), assumps.data() + assumps.size(), confLimit, 0,
            0, 0);
        if (status == -1) {
          allowedR[u] = fullMask;
          candMask[u] = 0;
          continue;
        }
        if (status == 1) {
          elimFromCadical(pSat, piVars, u);
          AddHotWitness(neededPis, piValsFull);
        }
        assumps.resize(baseAssumpLen);
      }

      while (candMask[u] != 0) {
        int c = __builtin_ctz(candMask[u]);
        assumps.resize(baseAssumpLen);
        for (int j = 0; j < m; ++j) {
          if (pVars[j] >= 0) {
            int bit = (c >> (m - 1 - j)) & 1;
            assumps.push_back(Abc_Var2Lit(pVars[j], !bit));
          }
        }
        assumps.push_back(muLit);

        int status = cadical_solver_solve(
            pSat, assumps.data(), assumps.data() + assumps.size(), confLimit, 0,
            0, 0);
        if (status == -1) {
          allowedR[u] |= (1u << c);
          candMask[u] &= ~(1u << c);
        } else if (status == 1) {
          elimFromCadical(pSat, piVars, u);
          AddHotWitness(neededPis, piValsFull);
          candMask[u] &= ~(1u << c);
        } else {
          solveHardPair(u, c);
        }
      }
    }

    cadical_solver_delete(pSat);
    cleanupTfoCache();
    return allowedR;
  }
};

// ============================================================
// Theorem F: Expand R -> V = R union S and Print
// ============================================================

static void ExpandAndPrintForMaxSet(const MaxInsideSet& ms,
                                    const std::vector<uint32_t>& allowedR,
                                    int l) {
  int n = static_cast<int>(ms.leaves.size());
  int m = static_cast<int>(ms.vReq.size());
  int nU = 1 << n;

  std::vector<int> optNodes;
  optNodes.reserve(ms.inside.size() - ms.vReq.size());
  {
    size_t i = 0, j = 0;
    while (i < ms.inside.size()) {
      if (j < ms.vReq.size() && ms.inside[i] == ms.vReq[j]) {
        ++i;
        ++j;
      } else {
        optNodes.push_back(ms.inside[i++]);
      }
    }
  }

  int maxExtra = l - m;
  int nOpt = static_cast<int>(optNodes.size());
  if (maxExtra > nOpt) maxExtra = nOpt;

  std::vector<int> subset;
  subset.reserve(maxExtra);

  auto emitV = [&](const std::vector<int>& extra) {
    std::vector<int> V = SortedUnion(ms.vReq, extra);
    int mv = static_cast<int>(V.size());
    int nCV = 1 << mv;

    for (int i = 0; i < mv; ++i) {
      if (i > 0) std::putchar(' ');
      std::printf("%d", V[i]);
    }
    std::putchar(':');
    for (int j = 0; j < n; ++j) {
      std::printf(" %d", ms.leaves[j]);
    }
    std::putchar(':');

    if (mv == m) {
      for (int u = 0; u < nU; ++u) {
        std::printf(" %X", allowedR[u]);
      }
      std::putchar('\n');
      return;
    }

    std::vector<int> rPosInV(m);
    for (int ri = 0, vi = 0; ri < m; ++ri) {
      while (V[vi] != ms.vReq[ri]) ++vi;
      rPosInV[ri] = vi;
    }

    std::vector<int> proj(nCV, 0);
    for (int c = 0; c < nCV; ++c) {
      int pr = 0;
      for (int ri = 0; ri < m; ++ri) {
        int bit = (c >> (mv - 1 - rPosInV[ri])) & 1;
        pr |= (bit << (m - 1 - ri));
      }
      proj[c] = pr;
    }

    for (int u = 0; u < nU; ++u) {
      uint32_t maskR = allowedR[u];
      uint32_t maskV = 0;
      for (int c = 0; c < nCV; ++c) {
        if ((maskR >> proj[c]) & 1u) maskV |= (1u << c);
      }
      std::printf(" %X", maskV);
    }
    std::putchar('\n');
  };

  auto enumSubsets = [&](auto& self, int startIdx, int rem) -> void {
    emitV(subset);
    if (rem == 0) return;
    for (int i = startIdx; i < nOpt; ++i) {
      subset.push_back(optNodes[i]);
      self(self, i + 1, rem - 1);
      subset.pop_back();
    }
  };

  enumSubsets(enumSubsets, 0, maxExtra);
}

// ============================================================
// Top-level Driver
// ============================================================

static void Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  NtkInfo ntk;
  ntk.Build(pNtk);
  if (ntk.topoAnds.empty()) return;

  Scratch sc;
  sc.Init(ntk.nObjMax);

  std::vector<std::vector<Cut>> nodeCuts = EnumerateMinimalKCuts(ntk, k);

  std::vector<ConnectedCore> cores =
      EnumerateConnectedCores(ntk, sc, nodeCuts, k, l);
  if (cores.empty()) return;

  std::vector<MaxInsideSet> maxSets = FindMaxInsideSets(ntk, sc, cores, k, l);
  if (maxSets.empty()) return;

  Step2Context s2(ntk);
  for (size_t mi = 0; mi < maxSets.size(); ++mi) {
    std::vector<uint32_t> allowedR = s2.ComputeFlex(sc, maxSets[mi]);
    ExpandAndPrintForMaxSet(maxSets[mi], allowedR, l);
  }
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  if (argc != 3) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    Abc_Print(-2, "\t        computes flexibility of maximum KL cuts\n");
    Abc_Print(-2, "\t<k>   : max number of leaves (2 <= k <= 6)\n");
    Abc_Print(-2, "\t<l>   : max number of roots (1 <= l <= 4)\n");
    return 1;
  }

  int k = std::atoi(argv[1]);
  int l = std::atoi(argv[2]);
  if (k < 1 || k > 6 || l < 1 || l > 4) {
    Abc_Print(-1, "Error: k must be in [1, 6] and l must be in [1, 4].\n");
    return 1;
  }

  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1,
              "Error: network is not a strashed AIG. Run \"strash\" first.\n");
    return 1;
  }

  Lsv_NtkKlFlex(pNtk, k, l);
  return 0;
}
