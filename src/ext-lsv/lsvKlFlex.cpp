#include "lsvKlFlex.h"

#include "sat/bsat/satSolver.h"
#include "sat/cnf/cnf.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <unordered_map>
#include <unordered_set>
#include <vector>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

namespace {

struct Cut {
  int n;
  int leaf[6];
  bool operator==(const Cut& o) const {
    if (n != o.n) return false;
    for (int i = 0; i < n; i++)
      if (leaf[i] != o.leaf[i]) return false;
    return true;
  }
};

struct CutHash {
  size_t operator()(const Cut& c) const {
    size_t h = (size_t)c.n;
    for (int i = 0; i < c.n; i++)
      h = h * 1315423911u + (size_t)(unsigned)c.leaf[i];
    return h;
  }
};

struct Sig {
  int nV;
  int nU;
  int V[4];
  int U[6];
  bool operator==(const Sig& o) const {
    if (nV != o.nV || nU != o.nU) return false;
    for (int i = 0; i < nV; i++)
      if (V[i] != o.V[i]) return false;
    for (int i = 0; i < nU; i++)
      if (U[i] != o.U[i]) return false;
    return true;
  }
};

struct SigHash {
  size_t operator()(const Sig& s) const {
    size_t h = (size_t)s.nV * 131u + (size_t)s.nU;
    for (int i = 0; i < s.nV; i++)
      h = h * 1315423911u + (size_t)(unsigned)s.V[i];
    for (int i = 0; i < s.nU; i++)
      h = h * 1315423911u + (size_t)(unsigned)s.U[i];
    return h;
  }
};

struct LeafKey {
  int n;
  int leaf[6];
  bool operator==(const LeafKey& o) const {
    if (n != o.n) return false;
    for (int i = 0; i < n; i++)
      if (leaf[i] != o.leaf[i]) return false;
    return true;
  }
};

struct LeafKeyHash {
  size_t operator()(const LeafKey& s) const {
    size_t h = (size_t)s.n;
    for (int i = 0; i < s.n; i++)
      h = h * 1315423911u + (size_t)(unsigned)s.leaf[i];
    return h;
  }
};

bool CutIsSubset(const Cut& a, const Cut& b) {
  if (a.n > b.n) return false;
  int i = 0, j = 0;
  while (i < a.n && j < b.n) {
    if (a.leaf[i] == b.leaf[j]) {
      i++;
      j++;
    } else if (a.leaf[i] > b.leaf[j]) {
      j++;
    } else {
      return false;
    }
  }
  return i == a.n;
}

void AddCut(std::vector<Cut>& vCuts, std::unordered_set<Cut, CutHash>& seen, const Cut& cut) {
  if (seen.find(cut) != seen.end()) return;
  for (size_t i = 0; i < vCuts.size(); i++)
    if (CutIsSubset(vCuts[i], cut)) return;
  for (size_t i = 0; i < vCuts.size();) {
    if (CutIsSubset(cut, vCuts[i])) {
      seen.erase(vCuts[i]);
      vCuts.erase(vCuts.begin() + (long)i);
    } else {
      i++;
    }
  }
  seen.insert(cut);
  vCuts.push_back(cut);
}

int UnionCut(const int* a, int na, const Cut& b, int nK, int* out) {
  int i = 0, j = 0, n = 0;
  int tmp[12];
  while (i < na && j < b.n) {
    if (a[i] < b.leaf[j])
      tmp[n++] = a[i++];
    else if (a[i] > b.leaf[j])
      tmp[n++] = b.leaf[j++];
    else {
      tmp[n++] = a[i++];
      j++;
    }
    if (n > nK) return -1;
  }
  while (i < na) {
    tmp[n++] = a[i++];
    if (n > nK) return -1;
  }
  while (j < b.n) {
    tmp[n++] = b.leaf[j++];
    if (n > nK) return -1;
  }
  for (int t = 0; t < n; t++) out[t] = tmp[t];
  return n;
}

bool ContainsSorted(const int* a, int n, int x) {
  int lo = 0, hi = n;
  while (lo < hi) {
    int mid = (lo + hi) >> 1;
    if (a[mid] < x)
      lo = mid + 1;
    else
      hi = mid;
  }
  return lo < n && a[lo] == x;
}

unsigned FullMask(int nV) {
  int nBits = 1 << nV;
  return (1u << nBits) - 1u;
}

class KlFlex {
 public:
  KlFlex(Abc_Ntk_t* pNtk, int nK, int nL) : pNtk(pNtk), nK(nK), nL(nL), best(0), stamp(1) {
    nObj = Abc_NtkObjNumMax(pNtk);
    cuts.assign(nObj, std::vector<Cut>());
    seenNode.assign(nObj, 0);
    interiorMark.assign(nObj, 0);
    pathSeen.assign(nObj, 0);
    pathYes.assign(nObj, 0);
  }

  void Run() {
    // A cut that contains every AND has exactly the circuit PIs as leaves, and
    // every AND that drives a PO is a root. When that cut exists it is maximum,
    // so the supersets of those roots are the complete answer.
    if (EmitFullNetwork()) return;
    EnumerateCuts();
    usable.clear();
    for (size_t i = 0; i < andIds.size(); i++) {
      int id = andIds[i];
      const std::vector<Cut>& cs = cuts[id];
      for (size_t ci = 0; ci < cs.size(); ci++) {
        if (ContainsSorted(cs[ci].leaf, cs[ci].n, id)) continue;
        Usable u;
        u.node = id;
        u.n = cs[ci].n;
        for (int t = 0; t < u.n; t++) u.leaf[t] = cs[ci].leaf[t];
        usable.push_back(u);
      }
    }
    PrepareCones();
    SeedBest();
    int emptyLeaves[1] = {0};
    Rec(0, 0, emptyLeaves, 0);
    for (size_t i = 0; i < bestCuts.size(); i++) PrintCut(bestCuts[i]);
  }

 private:
  Abc_Ntk_t* pNtk;
  int nK;
  int nL;
  int nObj;
  int best;
  unsigned stamp;
  std::vector<std::vector<Cut> > cuts;
  std::vector<int> andIds;
  std::vector<unsigned> seenNode;
  std::vector<unsigned> interiorMark;
  std::vector<unsigned> pathSeen;
  std::vector<unsigned> pathYes;
  std::vector<int> interiorIds;
  int roots[4];
  unsigned char leafReached[6];
  struct Usable {
    int node;
    int n;
    int leaf[6];
  };
  std::vector<Usable> usable;
  std::vector<std::vector<int> > compatLists;
  std::unordered_map<LeafKey, int, LeafKeyHash> compatId;
  std::unordered_set<Sig, SigHash> seen;
  std::vector<Sig> bestCuts;
  std::vector<int> maxCone;
  std::vector<int> coneOrder;

  void Bump() {
    if (++stamp == 0) {
      std::fill(seenNode.begin(), seenNode.end(), 0);
      std::fill(interiorMark.begin(), interiorMark.end(), 0);
      stamp = 1;
    }
  }

  void EnumerateCuts() {
    Abc_Obj_t* pObj;
    int i;
    Abc_NtkForEachCi(pNtk, pObj, i) {
      Cut c;
      c.n = 1;
      c.leaf[0] = (int)Abc_ObjId(pObj);
      cuts[Abc_ObjId(pObj)].push_back(c);
    }
    {
      Abc_Obj_t* pConst = Abc_AigConst1(pNtk);
      Cut c;
      c.n = 0;
      cuts[Abc_ObjId(pConst)].push_back(c);
    }
    Abc_AigForEachAnd(pNtk, pObj, i) {
      int id = (int)Abc_ObjId(pObj);
      andIds.push_back(id);
      std::unordered_set<Cut, CutHash> local;
      Cut triv;
      triv.n = 1;
      triv.leaf[0] = id;
      AddCut(cuts[id], local, triv);
      const std::vector<Cut>& v0 = cuts[Abc_ObjFaninId0(pObj)];
      const std::vector<Cut>& v1 = cuts[Abc_ObjFaninId1(pObj)];
      for (size_t a = 0; a < v0.size(); a++) {
        for (size_t b = 0; b < v1.size(); b++) {
          int merged[6];
          int nm = UnionCut(v0[a].leaf, v0[a].n, v1[b], nK, merged);
          if (nm < 0) continue;
          Cut u;
          u.n = nm;
          for (int t = 0; t < nm; t++) u.leaf[t] = merged[t];
          AddCut(cuts[id], local, u);
        }
      }
    }
  }

  int LeafPos(const int* leaves, int nLeaves, int id) const {
    for (int i = 0; i < nLeaves; i++)
      if (leaves[i] == id) return i;
    return -1;
  }

  bool IsRoot(int nRoots, int id) const {
    return ContainsSorted(roots, nRoots, id);
  }

  bool Walk(int nRoots, const int* leaves, int nLeaves, Abc_Obj_t* pObj) {
    int id = (int)Abc_ObjId(pObj);
    int lp = LeafPos(leaves, nLeaves, id);
    if (lp >= 0) {
      leafReached[lp] = 1;
      return true;
    }
    if (Abc_ObjIsCi(pObj)) return false;
    if (Abc_AigNodeIsConst(pObj)) return true;
    if (seenNode[id] == stamp) return true;
    seenNode[id] = stamp;
    if (!IsRoot(nRoots, id)) {
      interiorMark[id] = stamp;
      interiorIds.push_back(id);
    }
    if (!Abc_ObjIsNode(pObj)) return true;
    if (!Walk(nRoots, leaves, nLeaves, Abc_ObjFanin0(pObj))) return false;
    if (!Walk(nRoots, leaves, nLeaves, Abc_ObjFanin1(pObj))) return false;
    return true;
  }

  bool ReachPi(unsigned pathStamp, const int* leaves, int nLeaves, int selfId, Abc_Obj_t* pObj) {
    int id = (int)Abc_ObjId(pObj);
    if (id != selfId && LeafPos(leaves, nLeaves, id) >= 0) return false;
    if (Abc_ObjIsCi(pObj)) return true;
    if (Abc_AigNodeIsConst(pObj)) return false;
    if (pathSeen[id] == pathStamp) return pathYes[id] == pathStamp;
    pathSeen[id] = pathStamp;
    bool ok = false;
    if (Abc_ObjIsNode(pObj)) {
      ok = ReachPi(pathStamp, leaves, nLeaves, selfId, Abc_ObjFanin0(pObj)) ||
           ReachPi(pathStamp, leaves, nLeaves, selfId, Abc_ObjFanin1(pObj));
    }
    if (ok) pathYes[id] = pathStamp;
    return ok;
  }

  bool LeafEscapes(const int* leaves, int nLeaves, int leafId) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, leafId);
    if (Abc_ObjIsCi(pObj)) return true;
    if (!Abc_ObjIsNode(pObj)) return false;
    Bump();
    unsigned pathStamp = stamp;
    return ReachPi(pathStamp, leaves, nLeaves, leafId, Abc_ObjFanin0(pObj)) ||
           ReachPi(pathStamp, leaves, nLeaves, leafId, Abc_ObjFanin1(pObj));
  }

  bool Valid(int nRoots, const int* leaves, int nLeaves, int* pSize) {
    for (int i = 0; i < nRoots; i++)
      if (LeafPos(leaves, nLeaves, roots[i]) >= 0) return false;
    Bump();
    unsigned walkStamp = stamp;
    interiorIds.clear();
    memset(leafReached, 0, sizeof(leafReached));
    for (int i = 0; i < nRoots; i++) {
      if (!Walk(nRoots, leaves, nLeaves, Abc_NtkObj(pNtk, roots[i]))) return false;
    }
    for (int i = 0; i < nLeaves; i++)
      if (!leafReached[i]) return false;
    for (int i = 0; i < nLeaves; i++)
      if (!LeafEscapes(leaves, nLeaves, leaves[i])) return false;
    for (size_t i = 0; i < interiorIds.size(); i++) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, interiorIds[i]);
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) {
        if (Abc_ObjIsCo(pFanout)) return false;
        int fid = (int)Abc_ObjId(pFanout);
        if (interiorMark[fid] != walkStamp && !IsRoot(nRoots, fid)) return false;
      }
    }
    *pSize = nRoots + (int)interiorIds.size();
    return true;
  }

  int ConeOf(int node, const int* leaf, int nLeaf) {
    Bump();
    unsigned st = stamp;
    int cnt = 0;
    std::vector<int> stack(1, node);
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      if (seenNode[id] == st) continue;
      seenNode[id] = st;
      if (ContainsSorted(leaf, nLeaf, id)) continue;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
      if (!Abc_ObjIsNode(pObj)) continue;
      cnt++;
      Abc_Obj_t* fins[2] = {Abc_ObjFanin0(pObj), Abc_ObjFanin1(pObj)};
      for (int f = 0; f < 2; f++) {
        if (Abc_AigNodeIsConst(fins[f])) continue;
        stack.push_back((int)Abc_ObjId(fins[f]));
      }
    }
    return cnt;
  }

  void PrepareCones() {
    maxCone.assign(nObj, 0);
    for (size_t i = 0; i < usable.size(); i++) {
      int c = ConeOf(usable[i].node, usable[i].leaf, usable[i].n);
      if (c > maxCone[usable[i].node]) maxCone[usable[i].node] = c;
    }
    coneOrder.clear();
    for (size_t i = 0; i < andIds.size(); i++) coneOrder.push_back(andIds[i]);
    std::sort(coneOrder.begin(), coneOrder.end(), [&](int a, int b) {
      if (maxCone[a] != maxCone[b]) return maxCone[a] > maxCone[b];
      return a < b;
    });
  }

  void SeedBest() {
    for (size_t i = 0; i < usable.size(); i++) {
      roots[0] = usable[i].node;
      int size = 0;
      if (Valid(1, usable[i].leaf, usable[i].n, &size) && size > best) best = size;
    }
  }

  // Every node of a KL cut sits in the k-cone of one chosen root, so the size
  // cannot exceed the sum of those cones. Remaining roots add at most the
  // largest cones still available.
  int SizeBound(int nRoots, const int* leaves, int nLeaves) const {
    int bound = 0;
    for (int i = 0; i < nRoots; i++) bound += maxCone[roots[i]];
    int slots = nL - nRoots;
    for (size_t i = 0; i < coneOrder.size() && slots > 0; i++) {
      int id = coneOrder[i];
      if (ContainsSorted(roots, nRoots, id)) continue;
      if (ContainsSorted(leaves, nLeaves, id)) continue;
      if (maxCone[id] <= 0) break;
      bound += maxCone[id];
      slots--;
    }
    return bound;
  }

  // Returns false when this root/leaf set was already expanded.
  bool Consider(int nRoots, const int* leaves, int nLeaves) {
    Sig s;
    s.nV = nRoots;
    s.nU = nLeaves;
    for (int i = 0; i < nRoots; i++) s.V[i] = roots[i];
    for (int i = 0; i < nLeaves; i++) s.U[i] = leaves[i];
    if (!seen.insert(s).second) return false;
    if (SizeBound(nRoots, leaves, nLeaves) < best) return false;
    int size = 0;
    if (Valid(nRoots, leaves, nLeaves, &size)) {
      if (size > best) {
        best = size;
        bestCuts.clear();
        bestCuts.push_back(s);
      } else if (size == best) {
        bestCuts.push_back(s);
      }
    }
    return true;
  }

  bool HitsRoots(const int* leaf, int n, int nRoots) const {
    for (int i = 0; i < n; i++)
      if (ContainsSorted(roots, nRoots, leaf[i])) return true;
    return false;
  }

  int CompatOf(const int* leaves, int nLeaves) {
    LeafKey key;
    key.n = nLeaves;
    for (int i = 0; i < nLeaves; i++) key.leaf[i] = leaves[i];
    auto it = compatId.find(key);
    if (it != compatId.end()) return it->second;
    std::vector<int> ids;
    Cut probe;
    for (int i = 0; i < (int)usable.size(); i++) {
      probe.n = usable[i].n;
      for (int t = 0; t < probe.n; t++) probe.leaf[t] = usable[i].leaf[t];
      int merged[6];
      if (UnionCut(leaves, nLeaves, probe, nK, merged) < 0) continue;
      ids.push_back(i);
    }
    int id = (int)compatLists.size();
    compatLists.push_back(std::move(ids));
    compatId.emplace(key, id);
    return id;
  }

  void Rec(int startNode, int nRoots, const int* leaves, int nLeaves) {
    if (nRoots > 0 && !Consider(nRoots, leaves, nLeaves)) return;
    if (nRoots == nL) return;
    int cid = CompatOf(leaves, nLeaves);
    size_t nIds = compatLists[cid].size();
    for (size_t t = 0; t < nIds; t++) {
      const Usable& u = usable[compatLists[cid][t]];
      if (u.node <= startNode) continue;
      if (ContainsSorted(leaves, nLeaves, u.node)) continue;
      if (HitsRoots(u.leaf, u.n, nRoots)) continue;
      int merged[6];
      Cut probe;
      probe.n = u.n;
      for (int i = 0; i < u.n; i++) probe.leaf[i] = u.leaf[i];
      int nm = UnionCut(leaves, nLeaves, probe, nK, merged);
      if (nm < 0) continue;
      roots[nRoots] = u.node;
      Rec(u.node, nRoots + 1, merged, nm);
    }
  }

  void MarkTfo(const Sig& s, std::vector<char>& inTfo) const {
    std::vector<int> stack(s.V, s.V + s.nV);
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      if (inTfo[id]) continue;
      inTfo[id] = 1;
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) stack.push_back((int)Abc_ObjId(pFanout));
    }
  }

  Abc_Obj_t* BuildC(Abc_Ntk_t* pNew, Abc_Obj_t* pObj, std::vector<Abc_Obj_t*>& memo,
                    const std::vector<Abc_Obj_t*>& piOf, Abc_Aig_t* pMan) {
    int id = (int)Abc_ObjId(pObj);
    if (memo[id]) return memo[id];
    if (Abc_AigNodeIsConst(pObj)) return memo[id] = Abc_AigConst1(pNew);
    if (Abc_ObjIsCi(pObj)) return memo[id] = piOf[id];
    Abc_Obj_t* p0 =
        Abc_ObjNotCond(BuildC(pNew, Abc_ObjFanin0(pObj), memo, piOf, pMan), Abc_ObjFaninC0(pObj));
    Abc_Obj_t* p1 =
        Abc_ObjNotCond(BuildC(pNew, Abc_ObjFanin1(pObj), memo, piOf, pMan), Abc_ObjFaninC1(pObj));
    return memo[id] = Abc_AigAnd(pMan, p0, p1);
  }

  Abc_Obj_t* BuildCp(Abc_Ntk_t* pNew, Abc_Obj_t* pObj, std::vector<Abc_Obj_t*>& memoC,
                     std::vector<Abc_Obj_t*>& memoP, const std::vector<Abc_Obj_t*>& piOf,
                     const std::vector<Abc_Obj_t*>& rootOf, const std::vector<char>& inTfo,
                     Abc_Aig_t* pMan) {
    int id = (int)Abc_ObjId(pObj);
    if (memoP[id]) return memoP[id];
    if (rootOf[id]) return memoP[id] = rootOf[id];
    if (!inTfo[id]) return memoP[id] = BuildC(pNew, pObj, memoC, piOf, pMan);
    if (Abc_AigNodeIsConst(pObj)) return memoP[id] = Abc_AigConst1(pNew);
    if (Abc_ObjIsCi(pObj)) return memoP[id] = piOf[id];
    Abc_Obj_t* p0 = Abc_ObjNotCond(
        BuildCp(pNew, Abc_ObjFanin0(pObj), memoC, memoP, piOf, rootOf, inTfo, pMan),
        Abc_ObjFaninC0(pObj));
    Abc_Obj_t* p1 = Abc_ObjNotCond(
        BuildCp(pNew, Abc_ObjFanin1(pObj), memoC, memoP, piOf, rootOf, inTfo, pMan),
        Abc_ObjFaninC1(pObj));
    return memoP[id] = Abc_AigAnd(pMan, p0, p1);
  }

  void FillFull(const Sig& s, std::vector<unsigned>& masks) const {
    unsigned full = FullMask(s.nV);
    int n = 1 << s.nU;
    masks.assign(n, full);
  }

  void ComputeFlex(const Sig& s, std::vector<unsigned>& masks) {
    std::vector<char> inTfo(nObj, 0);
    MarkTfo(s, inTfo);
    std::vector<Abc_Obj_t*> affected;
    Abc_Obj_t* pPo;
    int i;
    Abc_NtkForEachPo(pNtk, pPo, i) {
      if (inTfo[Abc_ObjId(pPo)]) affected.push_back(pPo);
    }
    if (affected.empty()) {
      FillFull(s, masks);
      return;
    }

    Abc_Ntk_t* pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    pNew->pName = Extra_UtilStrsav("kl");
    Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
    std::vector<Abc_Obj_t*> piOf(nObj, NULL);
    std::vector<Abc_Obj_t*> rootOf(nObj, NULL);
    Abc_Obj_t* pCi;
    Abc_NtkForEachCi(pNtk, pCi, i) piOf[Abc_ObjId(pCi)] = Abc_NtkCreatePi(pNew);
    for (int r = 0; r < s.nV; r++) rootOf[s.V[r]] = Abc_NtkCreatePi(pNew);
    int nCiOrig = Abc_NtkCiNum(pNtk);

    std::vector<Abc_Obj_t*> memoC(nObj, NULL);
    std::vector<Abc_Obj_t*> memoP(nObj, NULL);
    Abc_Obj_t* pMu = NULL;
    for (size_t a = 0; a < affected.size(); a++) {
      Abc_Obj_t* pDriver = Abc_ObjFanin0(affected[a]);
      int fCompl = Abc_ObjFaninC0(affected[a]);
      Abc_Obj_t* pC = Abc_ObjNotCond(BuildC(pNew, pDriver, memoC, piOf, pMan), fCompl);
      Abc_Obj_t* pP = Abc_ObjNotCond(
          BuildCp(pNew, pDriver, memoC, memoP, piOf, rootOf, inTfo, pMan), fCompl);
      Abc_Obj_t* pXor = Abc_AigXor(pMan, pC, pP);
      pMu = pMu ? Abc_AigOr(pMan, pMu, pXor) : pXor;
    }
    Abc_Obj_t* pPoMu = Abc_NtkCreatePo(pNew);
    Abc_ObjAddFanin(pPoMu, pMu);
    for (int u = 0; u < s.nU; u++) {
      Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, s.U[u]);
      Abc_Obj_t* pVal = BuildC(pNew, pLeaf, memoC, piOf, pMan);
      Abc_Obj_t* pOut = Abc_NtkCreatePo(pNew);
      Abc_ObjAddFanin(pOut, pVal);
    }

    Aig_Man_t* pAig = Abc_NtkToDar(pNew, 0, 0);
    Cnf_Dat_t* pCnf = NULL;
    sat_solver* pSat = NULL;
    bool ok = pAig != NULL;
    if (ok) {
      pCnf = Cnf_Derive(pAig, Aig_ManCoNum(pAig));
      pSat = (sat_solver*)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
    }
    if (!ok || pCnf == NULL || pSat == NULL) {
      FillFull(s, masks);
    } else {
      int varMu = pCnf->pVarNums[Aig_ManCo(pAig, 0)->Id];
      int varU[6], varP[4];
      for (int u = 0; u < s.nU; u++) varU[u] = pCnf->pVarNums[Aig_ManCo(pAig, 1 + u)->Id];
      for (int r = 0; r < s.nV; r++)
        varP[r] = pCnf->pVarNums[Aig_ManCi(pAig, nCiOrig + r)->Id];
      int nAssign = 1 << s.nU;
      masks.assign(nAssign, 0);
      unsigned full = FullMask(s.nV);
      for (int u = 0; u < nAssign; u++) {
        lit lits[16];
        int nLits = 0;
        for (int t = 0; t < s.nU; t++) {
          int bit = (u >> (s.nU - 1 - t)) & 1;
          lits[nLits++] = Abc_Var2Lit(varU[t], bit ? 0 : 1);
        }
        int status = sat_solver_solve(pSat, lits, lits + nLits, 0, 0, 0, 0);
        if (status != l_True) {
          masks[u] = full;
          continue;
        }
        unsigned m = 0;
        int nC = 1 << s.nV;
        for (int c = 0; c < nC; c++) {
          nLits = 0;
          for (int t = 0; t < s.nU; t++) {
            int bit = (u >> (s.nU - 1 - t)) & 1;
            lits[nLits++] = Abc_Var2Lit(varU[t], bit ? 0 : 1);
          }
          for (int r = 0; r < s.nV; r++) {
            int bit = (c >> (s.nV - 1 - r)) & 1;
            lits[nLits++] = Abc_Var2Lit(varP[r], bit ? 0 : 1);
          }
          lits[nLits++] = Abc_Var2Lit(varMu, 0);
          status = sat_solver_solve(pSat, lits, lits + nLits, 0, 0, 0, 0);
          if (status != l_True) m |= 1u << c;
        }
        masks[u] = m;
        if (m == 0) fprintf(stderr, "lsv_kl_flex: empty flexibility for a produced minterm\n");
      }
    }
    if (pSat) sat_solver_delete(pSat);
    if (pCnf) Cnf_DataFree(pCnf);
    if (pAig) Aig_ManStop(pAig);
    Abc_NtkDelete(pNew);
  }

  void PrintCut(const Sig& s) {
    std::vector<unsigned> masks;
    ComputeFlex(s, masks);
    PrintMasks(s, masks);
  }

  void PrintMasks(const Sig& s, const std::vector<unsigned>& masks) const {
    printf("%d", s.V[0]);
    for (int i = 1; i < s.nV; i++) printf(" %d", s.V[i]);
    printf(":");
    for (int i = 0; i < s.nU; i++) printf(" %d", s.U[i]);
    printf(":");
    for (size_t i = 0; i < masks.size(); i++) printf(" %X", masks[i]);
    printf("\n");
  }

  // Leaves are all PIs and every pattern is realizable, so one 2^|U|-bit
  // simulation per root assignment matches the miter. |U| <= k <= 6.
  void ComputeFlexSim(const Sig& s, std::vector<unsigned>& masks) {
    int nAssign = 1 << s.nU;
    uint64_t keep = (s.nU >= 6) ? ~uint64_t(0) : ((uint64_t(1) << nAssign) - 1u);
    std::vector<int> leafOf(nObj, -1);
    std::vector<uint64_t> leafPat(s.nU, 0);
    for (int t = 0; t < s.nU; t++) {
      leafOf[s.U[t]] = t;
      int shift = s.nU - 1 - t;
      uint64_t pat = 0;
      for (int u = 0; u < nAssign; u++)
        if ((u >> shift) & 1) pat |= uint64_t(1) << u;
      leafPat[t] = pat;
    }
    std::vector<char> isRoot(nObj, 0);
    for (int r = 0; r < s.nV; r++) isRoot[s.V[r]] = 1;

    std::vector<uint64_t> val(nObj, 0);
    auto eval = [&](int forceC) {
      for (int id = 0; id < nObj; id++) {
        Abc_Obj_t* pObj = Abc_NtkObj(pNtk, id);
        if (!pObj) continue;
        if (Abc_AigNodeIsConst(pObj)) {
          val[id] = keep;
          continue;
        }
        if (Abc_ObjIsCi(pObj)) {
          int li = leafOf[id];
          val[id] = li >= 0 ? leafPat[li] : 0;
          continue;
        }
        if (!Abc_ObjIsNode(pObj)) continue;
        if (forceC >= 0 && isRoot[id]) {
          int r = 0;
          while (s.V[r] != id) r++;
          int bit = (forceC >> (s.nV - 1 - r)) & 1;
          val[id] = bit ? keep : 0;
          continue;
        }
        uint64_t a = val[Abc_ObjFaninId0(pObj)];
        uint64_t b = val[Abc_ObjFaninId1(pObj)];
        if (Abc_ObjFaninC0(pObj)) a = ~a;
        if (Abc_ObjFaninC1(pObj)) b = ~b;
        val[id] = (a & b) & keep;
      }
    };
    eval(-1);
    std::vector<uint64_t> orig;
    {
      Abc_Obj_t* pPo;
      int i;
      Abc_NtkForEachPo(pNtk, pPo, i) {
        uint64_t d = val[Abc_ObjFaninId0(pPo)];
        if (Abc_ObjFaninC0(pPo)) d = ~d;
        orig.push_back(d & keep);
      }
    }
    masks.assign(nAssign, 0);
    int nC = 1 << s.nV;
    for (int c = 0; c < nC; c++) {
      eval(c);
      uint64_t diff = 0;
      Abc_Obj_t* pPo;
      int i;
      int pi = 0;
      Abc_NtkForEachPo(pNtk, pPo, i) {
        uint64_t d = val[Abc_ObjFaninId0(pPo)];
        if (Abc_ObjFaninC0(pPo)) d = ~d;
        diff |= (d ^ orig[pi]) & keep;
        pi++;
      }
      for (int u = 0; u < nAssign; u++)
        if (((diff >> u) & 1) == 0) masks[u] |= 1u << c;
    }
    for (int u = 0; u < nAssign; u++)
      if (masks[u] == 0) fprintf(stderr, "lsv_kl_flex: empty flexibility for a produced minterm\n");
  }

  bool EmitOneFull(const std::vector<int>& must, const std::vector<int>& extra,
                   const std::vector<int>& pis, int nAnd, std::vector<Sig>& out) {
    Sig s;
    s.nV = (int)must.size() + (int)extra.size();
    s.nU = (int)pis.size();
    if (s.nV <= 0 || s.nV > 4 || s.nU <= 0 || s.nU > 6) return false;
    int a = 0, b = 0, w = 0;
    while (w < s.nV) {
      bool takeMust = b == (int)extra.size() || (a < (int)must.size() && must[a] < extra[b]);
      s.V[w++] = takeMust ? must[a++] : extra[b++];
    }
    for (int t = 0; t < s.nU; t++) s.U[t] = pis[t];
    for (int t = 0; t < s.nV; t++) roots[t] = s.V[t];
    int sz = 0;
    if (!Valid(s.nV, s.U, s.nU, &sz) || sz != nAnd) return false;
    out.push_back(s);
    return true;
  }

  bool RecFull(const std::vector<int>& must, std::vector<int>& extra, const std::vector<int>& opt,
               int start, int slots, const std::vector<int>& pis, int nAnd, std::vector<Sig>& out) {
    if (!EmitOneFull(must, extra, pis, nAnd, out)) return false;
    if (slots == 0) return true;
    for (int i = start; i < (int)opt.size(); i++) {
      extra.push_back(opt[i]);
      if (!RecFull(must, extra, opt, i + 1, slots - 1, pis, nAnd, out)) return false;
      extra.pop_back();
    }
    return true;
  }

  // Returns true when this routine has produced the complete output.
  bool EmitFullNetwork() {
    std::vector<int> ands;
    Abc_Obj_t* pObj;
    int i;
    Abc_AigForEachAnd(pNtk, pObj, i) ands.push_back((int)Abc_ObjId(pObj));
    if (ands.empty()) return true;
    std::vector<int> must;
    for (size_t a = 0; a < ands.size(); a++) {
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk, ands[a]), pFanout, j) {
        if (Abc_ObjIsCo(pFanout)) {
          must.push_back(ands[a]);
          break;
        }
      }
    }
    if ((int)must.size() > nL || must.empty()) return false;
    std::vector<char> reach(nObj, 0);
    std::vector<int> stack = must;
    for (size_t a = 0; a < must.size(); a++) reach[must[a]] = 1;
    std::vector<int> pis;
    while (!stack.empty()) {
      int id = stack.back();
      stack.pop_back();
      Abc_Obj_t* pCur = Abc_NtkObj(pNtk, id);
      if (!Abc_ObjIsNode(pCur)) continue;
      Abc_Obj_t* fins[2] = {Abc_ObjFanin0(pCur), Abc_ObjFanin1(pCur)};
      for (int f = 0; f < 2; f++) {
        Abc_Obj_t* pFan = fins[f];
        if (Abc_AigNodeIsConst(pFan)) continue;
        int gid = (int)Abc_ObjId(pFan);
        if (reach[gid]) continue;
        reach[gid] = 1;
        if (Abc_ObjIsCi(pFan))
          pis.push_back(gid);
        else
          stack.push_back(gid);
      }
    }
    int nReach = 0;
    for (size_t a = 0; a < ands.size(); a++)
      if (reach[ands[a]]) nReach++;
    if (nReach != (int)ands.size()) return false;
    if (pis.empty() || (int)pis.size() > nK) return false;
    std::sort(pis.begin(), pis.end());
    std::vector<char> isMust(nObj, 0);
    for (size_t a = 0; a < must.size(); a++) isMust[must[a]] = 1;
    std::vector<int> opt;
    for (size_t a = 0; a < ands.size(); a++)
      if (!isMust[ands[a]]) opt.push_back(ands[a]);
    std::vector<int> extra;
    std::vector<Sig> found;
    if (!RecFull(must, extra, opt, 0, nL - (int)must.size(), pis, (int)ands.size(), found))
      return false;
    for (size_t a = 0; a < found.size(); a++) {
      std::vector<unsigned> masks;
      ComputeFlexSim(found[a], masks);
      PrintMasks(found[a], masks);
    }
    return true;
  }
};

}  // namespace

void Lsv_NtkKlFlex(Abc_Ntk_t* pNtk, int nK, int nL) { KlFlex(pNtk, nK, nL).Run(); }
