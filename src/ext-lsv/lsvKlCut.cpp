#include "lsvKlCut.h"

#include <algorithm>
#include <set>

namespace
{

class KlCutSearch
{
public:
  KlCutSearch(Abc_Ntk_t *network, int leafLimit, int rootLimit,
              std::vector<Lsv_KlCut> &result)
      : pNtk(network), k(leafLimit), l(rootLimit), maximumCuts(result),
        bestSize(-1), isRoot(Abc_NtkObjNumMax(network), false)
  {
  }

  bool run()
  {
    if (!enumerateCuts(pNtk, k, cuts))
      return false;

    Abc_Obj_t *node;
    int i;
    Abc_NtkForEachNode(pNtk, node, i)
    {
      if (!Abc_AigNodeIsAnd(node))
        continue;
      const int id = Abc_ObjId(node);
      nodes.push_back(id);
      // Remove trivial cuts only after PA1 has finished using them upstream.
      CutList &nodeCuts = cuts[id];
      nodeCuts.erase(std::remove(nodeCuts.begin(), nodeCuts.end(), Cut{id}),
                     nodeCuts.end());
    }
    std::sort(nodes.begin(), nodes.end());

    for (int count = 1; count <= l && count <= static_cast<int>(nodes.size()); ++count)
      chooseRoots(0, count);
    return true;
  }

private:
  void chooseRoots(std::size_t begin, int remaining)
  {
    if (remaining == 0)
    {
      // V is fixed here, so deduplicating U also deduplicates the pair (V, U).
      seenLeaves.clear();
      combineCuts(0, Cut{});
      return;
    }
    for (std::size_t i = begin; i + remaining <= nodes.size(); ++i)
    {
      const int id = nodes[i];
      roots.push_back(id);
      isRoot[id] = true;
      chooseRoots(i + 1, remaining - 1);
      isRoot[id] = false;
      roots.pop_back();
    }
  }

  void combineCuts(std::size_t index, const Cut &leaves)
  {
    if (index == roots.size())
    {
      if (seenLeaves.insert(leaves).second)
        checkCandidate(leaves);
      return;
    }
    for (const Cut &nodeCut : cuts[roots[index]])
    {
      // A root in a partial union cannot disappear in subsequent unions.
      if (std::any_of(nodeCut.begin(), nodeCut.end(),
                       [this](int id) { return isRoot[id]; }))
        continue;
      Cut merged;
      if (mergeCuts(leaves, nodeCut, k, merged))
        combineCuts(index + 1, merged);
    }
  }

  bool leafHasPiPath(int leaf, const std::vector<char> &isLeaf) const
  {
    std::vector<char> visited(isLeaf.size(), false);
    Cut pending{leaf};
    while (!pending.empty())
    {
      const int id = pending.back();
      pending.pop_back();
      if (visited[id] || (id != leaf && isLeaf[id]))
        continue;
      visited[id] = true;
      Abc_Obj_t *node = Abc_NtkObj(pNtk, id);
      if (Abc_ObjIsPi(node))
        return true;
      if (Abc_AigNodeIsConst(node))
        continue;
      Abc_Obj_t *fanin;
      int i;
      Abc_ObjForEachFanin(node, fanin, i)
        pending.push_back(Abc_ObjId(fanin));
    }
    return false;
  }

  void checkCandidate(const Cut &leaves)
  {
    const int nodeCount = Abc_NtkObjNumMax(pNtk);
    std::vector<char> isLeaf(nodeCount, false);
    std::vector<char> visited(nodeCount, false);
    std::vector<char> isInterior(nodeCount, false);
    for (int id : leaves)
      isLeaf[id] = true;

    // K2: stop at leaves; reaching an unblocked PI invalidates the cut.
    Cut interior;
    Cut pending = roots;
    while (!pending.empty())
    {
      const int id = pending.back();
      pending.pop_back();
      if (visited[id])
        continue;
      visited[id] = true;
      if (isLeaf[id])
        continue;
      Abc_Obj_t *node = Abc_NtkObj(pNtk, id);
      if (Abc_ObjIsPi(node))
        return;
      // Constants are neither leaves nor interior AND nodes.
      if (Abc_AigNodeIsConst(node))
        continue;
      if (!isRoot[id])
      {
        interior.push_back(id);
        isInterior[id] = true;
      }
      Abc_Obj_t *fanin;
      int i;
      Abc_ObjForEachFanin(node, fanin, i)
        pending.push_back(Abc_ObjId(fanin));
    }

    // K3 needs both a root-to-leaf path and an unblocked leaf-to-PI path.
    for (int id : leaves)
      if (!visited[id] || !leafHasPiPath(id, isLeaf))
        return;

    // K4 also rejects PO fanouts, since a PO is neither interior nor a root.
    for (int id : interior)
    {
      Abc_Obj_t *fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk, id), fanout, i)
      {
        const int fanoutId = Abc_ObjId(fanout);
        if (!isInterior[fanoutId] && !isRoot[fanoutId])
          return;
      }
    }

    const int size = static_cast<int>(roots.size() + interior.size());
    if (size < bestSize)
      return;
    if (size > bestSize)
    {
      bestSize = size;
      maximumCuts.clear();
    }
    std::sort(interior.begin(), interior.end());
    maximumCuts.push_back({roots, leaves, interior});
  }

  Abc_Ntk_t *pNtk;
  int k;
  int l;
  std::vector<Lsv_KlCut> &maximumCuts;
  int bestSize;
  CutTable cuts;
  Cut nodes;
  Cut roots;
  std::vector<char> isRoot;
  std::set<Cut> seenLeaves;
};

} // namespace

bool Lsv_FindMaxKlCuts(Abc_Ntk_t *pNtk, int k, int l,
                       std::vector<Lsv_KlCut> &maximumCuts)
{
  maximumCuts.clear();
  if (!pNtk || !Abc_NtkIsStrash(pNtk) || !Abc_NtkIsComb(pNtk) ||
      k < 2 || k > 6 || l < 1 || l > 4)
    return false;
  return KlCutSearch(pNtk, k, l, maximumCuts).run();
}

bool Lsv_RunMaxKlCuts(Abc_Ntk_t *pNtk, int k, int l)
{
  std::vector<Lsv_KlCut> maximumCuts;
  if (!Lsv_FindMaxKlCuts(pNtk, k, l, maximumCuts))
    return false;
  for (const Lsv_KlCut &cut : maximumCuts)
  {
    for (std::size_t i = 0; i < cut.roots.size(); ++i)
      printf("%s%d", i == 0 ? "" : " ", cut.roots[i]);
    printf(":");
    for (int id : cut.leaves)
      printf(" %d", id);
    printf(": size=%d\n", cut.size());
  }
  return true;
}
