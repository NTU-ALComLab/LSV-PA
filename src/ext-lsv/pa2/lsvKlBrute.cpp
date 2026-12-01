#include <algorithm>

#include "ext-lsv/pa2/lsvKl.h"

// Reference implementation for testing (command lsv_kl_flex_bf). It shares no
// code with lsvKlCut.cpp / lsvKlFlex.cpp and follows the handout literally:
// every V with |V| <= l, every U with |U| <= k, (K2)-(K4) as defined, and the
// flexibility by simulating every PI assignment. Exponential: tiny networks
// only.

namespace {

struct Brute {
  Abc_Ntk_t* pNtk;
  int k, l;
  std::vector<int> ands, nodes;  // AND nodes; PIs + AND nodes
  std::vector<char> inU, inV, seen;
  std::vector<int> V, U;
  int best;
  std::vector<Lsv_KlCut_t>* result;

  // Traversal from V towards the PIs that stops at U. Returns 0 if it reaches
  // a PI outside U, i.e. (K2) fails.
  int Reach() {
    std::fill(seen.begin(), seen.end(), 0);
    std::vector<int> stack(V);
    for (size_t i = 0; i < V.size(); ++i) seen[V[i]] = 1;
    while (!stack.empty()) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, stack.back());
      stack.pop_back();
      Abc_Obj_t* pFanin;
      int i;
      Abc_ObjForEachFanin(pObj, pFanin, i) {
        int f = Abc_ObjId(pFanin);
        if (inU[f] || seen[f]) continue;
        if (Abc_ObjIsCi(pFanin)) return 0;
        seen[f] = 1;
        stack.push_back(f);
      }
    }
    return 1;
  }

  void Check() {
    if (!Reach()) return;  // (K2)
    std::vector<int> interior;
    for (size_t i = 0; i < seen.size(); ++i) {
      if (seen[i] && !inV[i]) interior.push_back((int)i);
    }
    // (K4): fanouts of interior nodes stay inside; no interior PO driver.
    for (size_t i = 0; i < interior.size(); ++i) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, interior[i]);
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pObj, pFanout, j) {
        int f = Abc_ObjId(pFanout);
        if (Abc_ObjIsCo(pFanout)) return;
        if (!inV[f] && std::find(interior.begin(), interior.end(), f) ==
                           interior.end()) {
          return;
        }
      }
    }
    // (K3): removing any single leaf must break (K2).
    for (size_t i = 0; i < U.size(); ++i) {
      inU[U[i]] = 0;
      int stillCut = Reach();
      inU[U[i]] = 1;
      if (stillCut) return;
    }
    int size = (int)(V.size() + interior.size());
    if (size < best) return;
    if (size > best) {
      best = size;
      result->clear();
    }
    Lsv_KlCut_t cut;
    cut.roots = V;
    cut.leaves = U;
    result->push_back(cut);
  }

  void PickU(size_t from) {
    if (!U.empty()) Check();
    if ((int)U.size() == k) return;
    for (size_t i = from; i < nodes.size(); ++i) {
      if (inV[nodes[i]]) continue;
      U.push_back(nodes[i]);
      inU[nodes[i]] = 1;
      PickU(i + 1);
      inU[nodes[i]] = 0;
      U.pop_back();
    }
  }

  void PickV(size_t from) {
    if (!V.empty()) PickU(0);
    if ((int)V.size() == l) return;
    for (size_t i = from; i < ands.size(); ++i) {
      V.push_back(ands[i]);
      inV[ands[i]] = 1;
      PickV(i + 1);
      inV[ands[i]] = 0;
      V.pop_back();
    }
  }
};

}  // namespace

int Lsv_NtkMaxKlCutsBrute(Abc_Ntk_t* pNtk, int k, int l,
                          std::vector<Lsv_KlCut_t>& result) {
  Brute b;
  b.pNtk = pNtk;
  b.k = k;
  b.l = l;
  b.best = 0;
  b.result = &result;
  result.clear();
  int nObj = Abc_NtkObjNumMax(pNtk);
  b.inU.assign(nObj, 0);
  b.inV.assign(nObj, 0);
  b.seen.assign(nObj, 0);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) { b.nodes.push_back(Abc_ObjId(pObj)); }
  Abc_AigForEachAnd(pNtk, pObj, i) {
    b.ands.push_back(Abc_ObjId(pObj));
    b.nodes.push_back(Abc_ObjId(pObj));
  }
  std::sort(b.nodes.begin(), b.nodes.end());
  b.PickV(0);
  std::sort(result.begin(), result.end());
  return result.empty() ? 0 : b.best;
}

// Values of all nodes under one PI assignment; nodes in roots are forced to
// the bits of c when force is set.
static void Lsv_BruteSim(Abc_Ntk_t* pNtk, int x, const std::vector<int>& roots,
                         int force, int c, std::vector<int>& val) {
  int m = (int)roots.size();
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) { val[Abc_ObjId(pObj)] = (x >> i) & 1; }
  val[Abc_ObjId(Abc_AigConst1(pNtk))] = 1;
  for (i = 0; i < Abc_NtkObjNumMax(pNtk); ++i) {
    pObj = Abc_NtkObj(pNtk, i);
    if (pObj == NULL || !Abc_AigNodeIsAnd(pObj)) continue;
    val[i] = (val[Abc_ObjFaninId0(pObj)] ^ Abc_ObjFaninC0(pObj)) &
             (val[Abc_ObjFaninId1(pObj)] ^ Abc_ObjFaninC1(pObj));
    if (force) {
      for (int j = 0; j < m; ++j) {
        if (roots[j] == i) val[i] = (c >> (m - 1 - j)) & 1;
      }
    }
  }
}

void Lsv_KlCutFlexBrute(Abc_Ntk_t* pNtk, const Lsv_KlCut_t& cut,
                        std::vector<unsigned>& flex) {
  int m = (int)cut.roots.size(), n = (int)cut.leaves.size();
  unsigned all = (1u << (1 << m)) - 1;
  std::vector<int> val(Abc_NtkObjNumMax(pNtk)), forced(val.size());
  std::vector<char> produced((size_t)1 << n, 0);
  std::vector<unsigned> bad((size_t)1 << n, 0);
  for (int x = 0; x < (1 << Abc_NtkPiNum(pNtk)); ++x) {
    Lsv_BruteSim(pNtk, x, cut.roots, 0, 0, val);
    int u = 0;
    for (int j = 0; j < n; ++j) u = (u << 1) | val[cut.leaves[j]];
    produced[u] = 1;
    for (int c = 0; c < (1 << m); ++c) {
      Lsv_BruteSim(pNtk, x, cut.roots, 1, c, forced);
      Abc_Obj_t* pPo;
      int i;
      Abc_NtkForEachPo(pNtk, pPo, i) {
        int d = Abc_ObjFaninId0(pPo);
        if (val[d] != forced[d]) bad[u] |= 1u << c;
      }
    }
  }
  flex.assign((size_t)1 << n, 0);
  for (int u = 0; u < (1 << n); ++u) {
    flex[u] = produced[u] ? (all & ~bad[u]) : all;
  }
}
