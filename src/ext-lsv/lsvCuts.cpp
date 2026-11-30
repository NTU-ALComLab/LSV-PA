#include "lsvCuts.h"

static Lsv_Cut Lsv_CutTrivial(int id) {
  Lsv_Cut cut;
  cut.cut_nodes[0] = id;
  cut.cut_size = 1;
  return cut;
}

bool Lsv_CutMerge(const Lsv_Cut& c0, const Lsv_Cut& c1, int k, Lsv_Cut& cut) {
  int p = 0, q = 0, n = 0;
  while (p < c0.cut_size || q < c1.cut_size) {
    if (n == k) return false;
    if (q == c1.cut_size || (p < c0.cut_size && c0.cut_nodes[p] < c1.cut_nodes[q]))
      cut.cut_nodes[n++] = c0.cut_nodes[p++];
    else if (p == c0.cut_size || c1.cut_nodes[q] < c0.cut_nodes[p])
      cut.cut_nodes[n++] = c1.cut_nodes[q++];
    else
      cut.cut_nodes[n++] = c0.cut_nodes[p++], q++;
  }
  cut.cut_size = n;
  return true;
}

static bool Lsv_CutIsEqual(const Lsv_Cut& a, const Lsv_Cut& b) {
  if (a.cut_size != b.cut_size) return false;
  for (int p = 0; p < a.cut_size; p++) {
    if (a.cut_nodes[p] != b.cut_nodes[p]) return false;
  }
  return true;
}

static void Lsv_CutAdd(std::vector<Lsv_Cut>& cuts, const Lsv_Cut& cut) {
  for (const Lsv_Cut& e : cuts) {
    if (Lsv_CutIsEqual(e, cut)) return;
  }
  cuts.push_back(cut);
}

void Lsv_NtkEnumerateCuts(Abc_Ntk_t* pNtk, int k, Lsv_CutTable& cuts) {
  cuts.assign(Abc_NtkObjNumMax(pNtk), std::vector<Lsv_Cut>());
  Abc_Obj_t* pObj;
  int i;

  // Constants need no leaves to separate them from PIs.
  Lsv_Cut empty;
  empty.cut_size = 0;
  cuts[Abc_ObjId(Abc_AigConst1(pNtk))].push_back(empty);
  // Primary inputs have only their trivial cut.
  Abc_NtkForEachCi(pNtk, pObj, i) {
    cuts[Abc_ObjId(pObj)].push_back(Lsv_CutTrivial(Abc_ObjId(pObj)));
  }

  // Explicit topological order, including dangling internal nodes.
  Vec_Ptr_t* nodes = Abc_NtkDfs(pNtk, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, nodes, pObj, i) {
    int id = Abc_ObjId(pObj);
    const std::vector<Lsv_Cut>& cuts0 = cuts[Abc_ObjFaninId0(pObj)];
    const std::vector<Lsv_Cut>& cuts1 = cuts[Abc_ObjFaninId1(pObj)];
    std::vector<Lsv_Cut>& res = cuts[id];

    res.push_back(Lsv_CutTrivial(id));
    Lsv_Cut cut;
    for (const Lsv_Cut& c0 : cuts0) {
      for (const Lsv_Cut& c1 : cuts1) {
        if (Lsv_CutMerge(c0, c1, k, cut)) Lsv_CutAdd(res, cut);
      }
    }
  }
  Vec_PtrFree(nodes);
}
