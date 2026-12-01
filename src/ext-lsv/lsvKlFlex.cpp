#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

struct Lsv_KlCut {
  std::vector<int> roots;   // V, ascending
  std::vector<int> leaves;  // U, ascending
  int size = 0;
};

struct Lsv_KlKey {
  std::vector<int> roots;
  std::vector<int> leaves;
  bool operator==(const Lsv_KlKey& o) const {
    return roots == o.roots && leaves == o.leaves;
  }
};

struct Lsv_KlKeyHash {
  size_t operator()(const Lsv_KlKey& k) const {
    size_t h = 1469598103934665603ULL;
    auto mix = [&](int x) {
      h ^= (size_t)(unsigned)x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    };
    mix((int)k.roots.size());
    for (int x : k.roots) mix(x);
    mix((int)k.leaves.size());
    for (int x : k.leaves) mix(x);
    return h;
  }
};

using CutList = std::vector<std::vector<int>>;

static std::vector<int> Lsv_MergeLeaves(const std::vector<int>& a,
                                        const std::vector<int>& b) {
  std::vector<int> out;
  out.reserve(a.size() + b.size());
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) {
      out.push_back(a[i]);
      ++i;
      ++j;
    } else if (a[i] < b[j]) {
      out.push_back(a[i++]);
    } else {
      out.push_back(b[j++]);
    }
  }
  while (i < a.size()) out.push_back(a[i++]);
  while (j < b.size()) out.push_back(b[j++]);
  return out;
}

static bool Lsv_SameVec(const std::vector<int>& a, const std::vector<int>& b) {
  return a.size() == b.size() && std::equal(a.begin(), a.end(), b.begin());
}

static bool Lsv_HasLeaves(const CutList& cuts, const std::vector<int>& leaves) {
  for (const auto& c : cuts)
    if (Lsv_SameVec(c, leaves)) return true;
  return false;
}

static bool Lsv_Intersects(const std::vector<int>& a, const std::vector<int>& b) {
  size_t i = 0, j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i] == b[j]) return true;
    if (a[i] < b[j])
      ++i;
    else
      ++j;
  }
  return false;
}

static void Lsv_EnumKCutsNode(Abc_Obj_t* pObj, int k,
                              std::vector<CutList>& allCuts) {
  int id = Abc_ObjId(pObj);
  CutList& cuts = allCuts[id];
  cuts.clear();
  cuts.push_back({id});

  if (Abc_ObjIsPi(pObj) || Abc_AigNodeIsConst(pObj)) return;
  if (!Abc_AigNodeIsAnd(pObj)) return;

  const CutList& cuts0 = allCuts[Abc_ObjId(Abc_ObjFanin0(pObj))];
  const CutList& cuts1 = allCuts[Abc_ObjId(Abc_ObjFanin1(pObj))];
  for (const auto& c0 : cuts0) {
    for (const auto& c1 : cuts1) {
      std::vector<int> leaves = Lsv_MergeLeaves(c0, c1);
      if ((int)leaves.size() > k) continue;
      if (Lsv_HasLeaves(cuts, leaves)) continue;
      cuts.push_back(std::move(leaves));
    }
  }
}

static void Lsv_ComputeAllKCuts(Abc_Ntk_t* pNtk, int k,
                                std::vector<CutList>& allCuts) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  allCuts.assign(nObjs, CutList());
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) Lsv_EnumKCutsNode(pObj, k, allCuts);
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);
  if (pConst1) Lsv_EnumKCutsNode(pConst1, k, allCuts);
  Abc_NtkForEachNode(pNtk, pObj, i) Lsv_EnumKCutsNode(pObj, k, allCuts);
}

static bool Lsv_CheckK2(Abc_Ntk_t* pNtk, const std::vector<int>& roots,
                        const std::vector<int>& leaves,
                        std::vector<int>& interior,
                        std::vector<char>& reachedLeaf) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<char> isLeaf(nObjs, 0), isRoot(nObjs, 0), visited(nObjs, 0);
  reachedLeaf.assign(nObjs, 0);
  for (int u : leaves) isLeaf[u] = 1;
  for (int v : roots) isRoot[v] = 1;

  std::vector<int> stack = roots;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    if (id < 0 || id >= nObjs) return false;
    if (isLeaf[id]) {
      reachedLeaf[id] = 1;
      continue;
    }
    if (visited[id]) continue;
    visited[id] = 1;
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
    if (Abc_ObjIsPi(pObj)) return false;
    if (Abc_AigNodeIsConst(pObj)) continue;
    if (!Abc_AigNodeIsAnd(pObj)) return false;
    stack.push_back(Abc_ObjId(Abc_ObjFanin0(pObj)));
    stack.push_back(Abc_ObjId(Abc_ObjFanin1(pObj)));
  }

  interior.clear();
  for (int id = 0; id < nObjs; id++) {
    if (!visited[id] || isRoot[id] || isLeaf[id]) continue;
    if (Abc_AigNodeIsAnd(Abc_NtkObj(pNtk, id))) interior.push_back(id);
  }
  return true;
}

static bool Lsv_ReachPiAvoiding(Abc_Ntk_t* pNtk, int start,
                                const std::vector<char>& forbidden,
                                std::vector<char>& vis, int travMark) {
  if (start < 0 || forbidden[start]) return false;
  Abc_Obj_t* pObj = Abc_NtkObj(pNtk, start);
  if (Abc_ObjIsPi(pObj)) return true;
  if (Abc_AigNodeIsConst(pObj) || !Abc_AigNodeIsAnd(pObj)) return false;
  if (vis[start] == travMark) return false;
  vis[start] = travMark;
  if (Lsv_ReachPiAvoiding(pNtk, Abc_ObjId(Abc_ObjFanin0(pObj)), forbidden, vis,
                          travMark))
    return true;
  return Lsv_ReachPiAvoiding(pNtk, Abc_ObjId(Abc_ObjFanin1(pObj)), forbidden, vis,
                             travMark);
}

static bool Lsv_CheckK3(Abc_Ntk_t* pNtk, const std::vector<int>& leaves,
                        const std::vector<char>& reachedLeaf) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<char> forbidden(nObjs, 0), vis(nObjs, 0);
  int travMark = 1;
  for (int u : leaves) {
    if (!reachedLeaf[u]) return false;
    std::fill(forbidden.begin(), forbidden.end(), 0);
    for (int o : leaves)
      if (o != u) forbidden[o] = 1;
    ++travMark;
    if (travMark == 0) {
      std::fill(vis.begin(), vis.end(), 0);
      travMark = 1;
    }
    if (!Lsv_ReachPiAvoiding(pNtk, u, forbidden, vis, travMark)) return false;
  }
  return true;
}

static bool Lsv_CheckK4(Abc_Ntk_t* pNtk, const std::vector<int>& roots,
                        const std::vector<int>& interior) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<char> isRoot(nObjs, 0), isInterior(nObjs, 0);
  for (int v : roots) isRoot[v] = 1;
  for (int x : interior) isInterior[x] = 1;
  for (int id : interior) {
    Abc_Obj_t *pObj = Abc_NtkObj(pNtk, id), *pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      if (Abc_ObjIsCo(pFanout)) return false;
      int fid = Abc_ObjId(pFanout);
      if (!isInterior[fid] && !isRoot[fid]) return false;
    }
  }
  return true;
}

static bool Lsv_ValidateKlCut(Abc_Ntk_t* pNtk, const std::vector<int>& roots,
                              const std::vector<int>& leaves, int* pSize) {
  if (roots.empty() || leaves.empty()) return false;
  if (Lsv_Intersects(roots, leaves)) return false;
  std::vector<int> interior;
  std::vector<char> reachedLeaf;
  if (!Lsv_CheckK2(pNtk, roots, leaves, interior, reachedLeaf)) return false;
  if (!Lsv_CheckK3(pNtk, leaves, reachedLeaf)) return false;
  if (!Lsv_CheckK4(pNtk, roots, interior)) return false;
  *pSize = (int)roots.size() + (int)interior.size();
  return true;
}

static void Lsv_AddCut(Abc_Ntk_t* pNtk, std::vector<int> roots,
                       std::vector<int> leaves, std::vector<Lsv_KlCut>& out,
                       std::unordered_set<Lsv_KlKey, Lsv_KlKeyHash>& seen) {
  std::sort(roots.begin(), roots.end());
  roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
  std::sort(leaves.begin(), leaves.end());
  leaves.erase(std::unique(leaves.begin(), leaves.end()), leaves.end());
  int size = 0;
  if (!Lsv_ValidateKlCut(pNtk, roots, leaves, &size)) return;
  Lsv_KlKey key{roots, leaves};
  if (!seen.insert(key).second) return;
  Lsv_KlCut cut;
  cut.roots = std::move(roots);
  cut.leaves = std::move(leaves);
  cut.size = size;
  out.push_back(std::move(cut));
}

static void Lsv_ForSubsets(const std::vector<int>& cand, int lMax,
                           const std::function<void(const std::vector<int>&)>& fn) {
  int n = (int)cand.size();
  if (n == 0 || lMax <= 0) return;
  int lim = std::min(n, lMax);
  if (n > 20) return;  // only used for small nets / small regions
  int full = 1 << n;
  for (int mask = 1; mask < full; mask++) {
    int pc = 0;
    for (int t = mask; t; t >>= 1) pc += (t & 1);
    if (pc > lim) continue;
    std::vector<int> s;
    for (int i = 0; i < n; i++)
      if (mask & (1 << i)) s.push_back(cand[i]);
    fn(s);
  }
}

static void Lsv_TryCutProduct(Abc_Ntk_t* pNtk, const std::vector<int>& roots,
                              const std::vector<CutList>& allCuts, int k,
                              std::vector<Lsv_KlCut>& out,
                              std::unordered_set<Lsv_KlKey, Lsv_KlKeyHash>& seen) {
  if (roots.empty() || (int)roots.size() > 4) return;
  std::function<void(int, std::vector<int>)> rec = [&](int idx,
                                                       std::vector<int> uni) {
    if (idx == (int)roots.size()) {
      if (!uni.empty() && (int)uni.size() <= k)
        Lsv_AddCut(pNtk, roots, uni, out, seen);
      return;
    }
    for (const auto& c : allCuts[roots[idx]]) {
      std::vector<int> merged = Lsv_MergeLeaves(uni, c);
      if ((int)merged.size() > k) continue;
      if (Lsv_Intersects(roots, merged)) continue;
      rec(idx + 1, std::move(merged));
    }
  };
  rec(0, {});
}

static std::vector<Lsv_KlCut> Lsv_EnumKlCuts(Abc_Ntk_t* pNtk, int k, int l) {
  std::vector<CutList> allCuts;
  Lsv_ComputeAllKCuts(pNtk, k, allCuts);

  std::vector<Lsv_KlCut> out;
  std::unordered_set<Lsv_KlKey, Lsv_KlKeyHash> seen;
  Abc_Obj_t* pObj;
  int i;

  std::vector<int> andIds;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    if (Abc_AigNodeIsAnd(pObj)) andIds.push_back((int)Abc_ObjId(pObj));
  }

  // Small AIG: complete root-combination (covers Fig.1 exactly).
  if ((int)andIds.size() <= 64) {
    Lsv_ForSubsets(andIds, l, [&](const std::vector<int>& S) {
      Lsv_TryCutProduct(pNtk, S, allCuts, k, out, seen);
    });
    return out;
  }

  // Larger AIG: single-root cuts + promote interior + sibling pairs.
  for (int v : andIds) {
    for (const auto& U : allCuts[v]) {
      if (Lsv_Intersects(std::vector<int>{v}, U)) continue;
      std::vector<int> interior;
      std::vector<char> reached;
      if (!Lsv_CheckK2(pNtk, {v}, U, interior, reached)) continue;
      if (!Lsv_CheckK3(pNtk, U, reached)) continue;
      if (!Lsv_CheckK4(pNtk, {v}, interior)) continue;

      Lsv_AddCut(pNtk, {v}, U, out, seen);

      std::vector<int> cand = {v};
      cand.insert(cand.end(), interior.begin(), interior.end());
      if ((int)cand.size() <= 14) {
        Lsv_ForSubsets(cand, l, [&](const std::vector<int>& S) {
          Lsv_AddCut(pNtk, S, U, out, seen);
        });
      } else if (l >= 2) {
        int take = std::min((int)interior.size(), 16);
        for (int t = 0; t < take; t++) {
          int a = interior[(int)interior.size() - 1 - t];
          Lsv_AddCut(pNtk, {std::min(v, a), std::max(v, a)}, U, out, seen);
        }
      }
    }
  }

  if (l >= 2) {
    Abc_NtkForEachNode(pNtk, pObj, i) {
      if (!Abc_AigNodeIsAnd(pObj)) continue;
      Abc_Obj_t* f0 = Abc_ObjFanin0(pObj);
      Abc_Obj_t* f1 = Abc_ObjFanin1(pObj);
      if (!Abc_AigNodeIsAnd(f0) || !Abc_AigNodeIsAnd(f1)) continue;
      int a = (int)Abc_ObjId(f0), b = (int)Abc_ObjId(f1);
      if (a == b) continue;
      std::vector<int> pair = {std::min(a, b), std::max(a, b)};
      Lsv_TryCutProduct(pNtk, pair, allCuts, k, out, seen);
    }
  }

  return out;
}

static Abc_Obj_t* Lsv_CopyChild(Abc_Obj_t* pObj, int iFanin,
                                const std::vector<Abc_Obj_t*>& copy) {
  Abc_Obj_t* pFanin = Abc_ObjFanin(pObj, iFanin);
  return Abc_ObjNotCond(copy[Abc_ObjId(pFanin)], Abc_ObjFaninC(pObj, iFanin));
}

static Abc_Ntk_t* Lsv_BuildFlexMiter(Abc_Ntk_t* pNtk,
                                     const std::vector<int>& roots,
                                     const std::vector<int>& leaves) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int nPi = Abc_NtkPiNum(pNtk);
  int m = (int)roots.size();

  Abc_Ntk_t* pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  pNew->pName = Extra_UtilStrsav("kl_flex_miter");

  std::vector<Abc_Obj_t*> pisX(nPi, NULL), pisP(m, NULL);
  for (int i = 0; i < nPi; i++) {
    pisX[i] = Abc_NtkCreatePi(pNew);
    Abc_ObjAssignName(pisX[i], Abc_ObjName(Abc_NtkPi(pNtk, i)), NULL);
  }
  for (int j = 0; j < m; j++) {
    pisP[j] = Abc_NtkCreatePi(pNew);
    char name[64];
    sprintf(name, "p_%d", roots[j]);
    Abc_ObjAssignName(pisP[j], name, NULL);
  }

  std::vector<char> isRoot(nObjs, 0);
  std::vector<int> rootIdx(nObjs, -1);
  for (int j = 0; j < m; j++) {
    isRoot[roots[j]] = 1;
    rootIdx[roots[j]] = j;
  }

  std::vector<Abc_Obj_t*> copyC(nObjs, NULL), copyP(nObjs, NULL);
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);
  if (pConst1) {
    copyC[Abc_ObjId(pConst1)] = Abc_AigConst1(pNew);
    copyP[Abc_ObjId(pConst1)] = Abc_AigConst1(pNew);
  }

  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) {
    copyC[Abc_ObjId(pObj)] = pisX[i];
    copyP[Abc_ObjId(pObj)] = pisX[i];
  }

  Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    copyC[id] = Abc_AigAnd(pMan, Lsv_CopyChild(pObj, 0, copyC),
                           Lsv_CopyChild(pObj, 1, copyC));
    if (isRoot[id])
      copyP[id] = pisP[rootIdx[id]];
    else
      copyP[id] = Abc_AigAnd(pMan, Lsv_CopyChild(pObj, 0, copyP),
                             Lsv_CopyChild(pObj, 1, copyP));
  }

  Abc_Obj_t* pMu = Abc_ObjNot(Abc_AigConst1(pNew));
  Abc_NtkForEachPo(pNtk, pObj, i) {
    Abc_Obj_t* fC =
        Abc_ObjNotCond(copyC[Abc_ObjId(Abc_ObjFanin0(pObj))], Abc_ObjFaninC0(pObj));
    Abc_Obj_t* fP =
        Abc_ObjNotCond(copyP[Abc_ObjId(Abc_ObjFanin0(pObj))], Abc_ObjFaninC0(pObj));
    pMu = Abc_AigOr(pMan, pMu, Abc_AigXor(pMan, fC, fP));
  }
  Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), pMu);
  for (int u : leaves) Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), copyC[u]);
  return pNew;
}

static std::string Lsv_MaskToHex(uint32_t mask) {
  char buf[16];
  sprintf(buf, "%X", mask);
  return std::string(buf);
}

static std::vector<int> Lsv_CollectTfoAnds(Abc_Ntk_t* pNtk,
                                           const std::vector<int>& roots) {
  int nObjs = Abc_NtkObjNumMax(pNtk);
  std::vector<char> inTfo(nObjs, 0);
  std::vector<int> stack = roots;
  for (int r : roots) inTfo[r] = 1;
  while (!stack.empty()) {
    int id = stack.back();
    stack.pop_back();
    Abc_Obj_t *pObj = Abc_NtkObj(pNtk, id), *pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      if (Abc_ObjIsCo(pFanout)) continue;
      int fid = Abc_ObjId(pFanout);
      if (inTfo[fid]) continue;
      inTfo[fid] = 1;
      stack.push_back(fid);
    }
  }
  std::vector<int> order;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachNode(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (inTfo[id]) order.push_back(id);
  }
  return order;
}

static void Lsv_SimEvalNode(Abc_Obj_t* pObj, std::vector<uint64_t>& val) {
  int id = Abc_ObjId(pObj);
  uint64_t in0 = val[Abc_ObjId(Abc_ObjFanin0(pObj))];
  uint64_t in1 = val[Abc_ObjId(Abc_ObjFanin1(pObj))];
  if (Abc_ObjFaninC0(pObj)) in0 = ~in0;
  if (Abc_ObjFaninC1(pObj)) in1 = ~in1;
  val[id] = in0 & in1;
}

static void Lsv_SimPrefilter(Abc_Ntk_t* pNtk, const Lsv_KlCut& cut,
                             std::vector<char>& reachable,
                             std::vector<uint32_t>& disallowed,
                             std::vector<uint32_t>& knownAllowed) {
  int n = (int)cut.leaves.size();
  int m = (int)cut.roots.size();
  int nPi = Abc_NtkPiNum(pNtk);
  int nObjs = Abc_NtkObjNumMax(pNtk);
  int nU = 1 << n;
  int nC = 1 << m;
  reachable.assign(nU, 0);
  disallowed.assign(nU, 0);
  knownAllowed.assign(nU, 0);

  std::vector<int> tfo = Lsv_CollectTfoAnds(pNtk, cut.roots);
  std::vector<char> isRoot(nObjs, 0);
  for (int r : cut.roots) isRoot[r] = 1;

  std::vector<uint64_t> val(nObjs, 0), valF(nObjs, 0);
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);
  int constId = pConst1 ? (int)Abc_ObjId(pConst1) : -1;
  int nPo = Abc_NtkPoNum(pNtk);
  std::vector<uint64_t> poNormal(nPo), poForced(nPo);

  auto patternFromBits = [](const std::vector<int>& ids,
                            const std::vector<uint64_t>& v, int lane) {
    int pat = 0;
    int nIds = (int)ids.size();
    for (int i = 0; i < nIds; i++) {
      int bit = (int)((v[ids[i]] >> lane) & 1ULL);
      pat |= bit << (nIds - 1 - i);
    }
    return pat;
  };

  Abc_Obj_t* pObj;
  int ii;
  int nBatch = (nPi > 64) ? 32 : 16;

  for (int batch = 0; batch < nBatch; batch++) {
    if (constId >= 0) val[constId] = ~0ULL;
    Abc_NtkForEachPi(pNtk, pObj, ii) {
      uint64_t r = ((uint64_t)rand() << 32) ^ ((uint64_t)rand() << 16) ^
                   (uint64_t)rand() ^ ((uint64_t)batch * 0x9e3779b97f4a7c15ULL);
      val[Abc_ObjId(pObj)] = r;
    }
    Abc_NtkForEachNode(pNtk, pObj, ii) Lsv_SimEvalNode(pObj, val);
    Abc_NtkForEachPo(pNtk, pObj, ii) {
      uint64_t x = val[Abc_ObjId(Abc_ObjFanin0(pObj))];
      if (Abc_ObjFaninC0(pObj)) x = ~x;
      poNormal[ii] = x;
    }

    for (int lane = 0; lane < 64; lane++) {
      int uPat = patternFromBits(cut.leaves, val, lane);
      int cPat = patternFromBits(cut.roots, val, lane);
      reachable[uPat] = 1;
      knownAllowed[uPat] |= (1u << cPat);
    }

    for (int cPat = 0; cPat < nC; cPat++) {
      valF = val;
      for (int j = 0; j < m; j++) {
        int bit = (cPat >> (m - 1 - j)) & 1;
        valF[cut.roots[j]] = bit ? ~0ULL : 0ULL;
      }
      for (int id : tfo) {
        if (isRoot[id]) continue;
        Lsv_SimEvalNode(Abc_NtkObj(pNtk, id), valF);
      }
      Abc_NtkForEachPo(pNtk, pObj, ii) {
        uint64_t x = valF[Abc_ObjId(Abc_ObjFanin0(pObj))];
        if (Abc_ObjFaninC0(pObj)) x = ~x;
        poForced[ii] = x;
      }
      uint64_t diff = 0;
      for (int p = 0; p < nPo; p++) diff |= (poNormal[p] ^ poForced[p]);
      if (!diff) continue;
      for (int lane = 0; lane < 64; lane++) {
        if (((diff >> lane) & 1ULL) == 0) continue;
        int uPat = patternFromBits(cut.leaves, val, lane);
        disallowed[uPat] |= (1u << cPat);
      }
    }
  }
}

static std::vector<std::string> Lsv_ComputeFlexibility(Abc_Ntk_t* pNtk,
                                                       const Lsv_KlCut& cut) {
  int n = (int)cut.leaves.size();
  int m = (int)cut.roots.size();
  int nPi = Abc_NtkPiNum(pNtk);
  int nU = 1 << n;
  int nC = 1 << m;
  uint32_t allMask = (nC >= 32) ? 0xFFFFFFFFu : ((1u << nC) - 1u);

  std::vector<char> reachable;
  std::vector<uint32_t> disallowed, knownAllowed;
  Lsv_SimPrefilter(pNtk, cut, reachable, disallowed, knownAllowed);

  std::vector<std::string> result(nU, "0");
  Abc_Ntk_t* pMiter = Lsv_BuildFlexMiter(pNtk, cut.roots, cut.leaves);
  Aig_Man_t* pAig = Abc_NtkToDar(pMiter, 0, 0);
  if (!pAig) {
    Abc_NtkDelete(pMiter);
    return result;
  }
  Cnf_Dat_t* pCnf = Cnf_Derive(pAig, Aig_ManCoNum(pAig));
  sat_solver* pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
  if (!pSat) {
    Cnf_DataFree(pCnf);
    Aig_ManStop(pAig);
    Abc_NtkDelete(pMiter);
    return result;
  }

  std::vector<int> varU(n), varP(m);
  for (int i = 0; i < n; i++)
    varU[i] = pCnf->pVarNums[Aig_ObjId(Aig_ManCo(pAig, 1 + i))];
  for (int j = 0; j < m; j++)
    varP[j] = pCnf->pVarNums[Aig_ObjId(Aig_ManCi(pAig, nPi + j))];
  int varMu = pCnf->pVarNums[Aig_ObjId(Aig_ManCo(pAig, 0))];

  std::vector<int> lits;
  lits.reserve(n + m + 1);

  for (int uPat = 0; uPat < nU; uPat++) {
    lits.clear();
    for (int i = 0; i < n; i++) {
      int bit = (uPat >> (n - 1 - i)) & 1;
      lits.push_back(Abc_Var2Lit(varU[i], bit ? 0 : 1));
    }

    if (!reachable[uPat]) {
      int st = sat_solver_solve(pSat, lits.data(), lits.data() + (int)lits.size(), 0,
                               0, 0, 0);
      if (st == l_False) {
        result[uPat] = Lsv_MaskToHex(allMask);
        continue;
      }
      reachable[uPat] = 1;
    }

    uint32_t mask = knownAllowed[uPat] & ~disallowed[uPat];
    for (int cPat = 0; cPat < nC; cPat++) {
      uint32_t bit = (1u << cPat);
      if (disallowed[uPat] & bit) continue;
      if (mask & bit) continue;

      std::vector<int> lits2 = lits;
      for (int j = 0; j < m; j++) {
        int b = (cPat >> (m - 1 - j)) & 1;
        lits2.push_back(Abc_Var2Lit(varP[j], b ? 0 : 1));
      }
      lits2.push_back(Abc_Var2Lit(varMu, 0));
      int st = sat_solver_solve(pSat, lits2.data(), lits2.data() + (int)lits2.size(),
                               0, 0, 0, 0);
      if (st == l_False) mask |= bit;
    }
    result[uPat] = Lsv_MaskToHex(mask);
  }

  sat_solver_delete(pSat);
  Cnf_DataFree(pCnf);
  Aig_ManStop(pAig);
  Abc_NtkDelete(pMiter);
  return result;
}

static void Lsv_PrintKlCutFlex(const Lsv_KlCut& cut,
                               const std::vector<std::string>& flex) {
  for (size_t i = 0; i < cut.roots.size(); i++) {
    if (i) printf(" ");
    printf("%d", cut.roots[i]);
  }
  printf(": ");
  for (size_t i = 0; i < cut.leaves.size(); i++) {
    if (i) printf(" ");
    printf("%d", cut.leaves[i]);
  }
  printf(":");
  for (const auto& f : flex) printf(" %s", f.c_str());
  printf("\n");
}

static void Lsv_RunKlFlex(Abc_Ntk_t* pNtk, int k, int l) {
  std::vector<Lsv_KlCut> cuts = Lsv_EnumKlCuts(pNtk, k, l);
  if (cuts.empty()) return;

  int maxSize = 0;
  for (const auto& c : cuts) maxSize = std::max(maxSize, c.size);

  for (const auto& c : cuts) {
    if (c.size != maxSize) continue;
    std::vector<std::string> flex = Lsv_ComputeFlexibility(pNtk, c);
    Lsv_PrintKlCutFlex(c, flex);
  }
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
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
  if (globalUtilOptind + 1 >= argc) goto usage;

  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 2 || k > 6) {
      Abc_Print(-1, "k must be in [2, 6].\n");
      return 1;
    }
    if (l < 1 || l > 4) {
      Abc_Print(-1, "l must be in [1, 4].\n");
      return 1;
    }
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "lsv_kl_flex: network is not an AIG; run \"strash\" first.\n");
      return 1;
    }
    Lsv_RunKlFlex(pNtk, k, l);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        find maximum KL cuts and print their flexibility\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
