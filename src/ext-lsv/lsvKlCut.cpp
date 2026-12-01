#include "lsvKlCut.h"

#include <algorithm>
#include <set>
#include <utility>

namespace
{

class KlCutSearch
{
public:
  KlCutSearch(Abc_Ntk_t *network, int leafLimit, int rootLimit,
              std::vector<Lsv_KlCut> &result)
      : pNtk(network), k(leafLimit), l(rootLimit), maximumCuts(result),
        isRoot(Abc_NtkObjNumMax(network), false),
        leafMarks(isRoot.size(), 0), visitedMarks(isRoot.size(), 0),
        interiorMarks(isRoot.size(), 0), piPathMarks(isRoot.size(), 0),
        lastDescendant(isRoot.size(), 0), candidateId(0), piPathId(0)
  {
  }

  bool run()
  {
    if (!enumerateCuts(pNtk, k, cuts))
      return false;

    Abc_Obj_t *node;
    int i;
    // DFS returns fanins before fanouts, including dangling AND nodes.
    Vec_Ptr_t *topologicalNodes = Abc_NtkDfs(pNtk, 1);
    Vec_PtrForEachEntry(Abc_Obj_t *, topologicalNodes, node, i)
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
    Vec_PtrFree(topologicalNodes);

    for (std::size_t index = 0; index < nodes.size(); ++index)
      lastDescendant[nodes[index]] = index;
    for (std::size_t index = nodes.size(); index > 0; --index)
    {
      const int id = nodes[index - 1];
      Abc_Obj_t *fanout;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk, id), fanout, i)
        if (Abc_AigNodeIsAnd(fanout))
          lastDescendant[id] = std::max(lastDescendant[id],
                                        lastDescendant[Abc_ObjId(fanout)]);
    }

    // The empty V has one possible leaf set: the empty union.
    search(0, CutList{Cut{}});

    // Keep every legal cut throughout the search; filter by size only now.
    if (!maximumCuts.empty())
    {
      const int bestSize = std::max_element(maximumCuts.begin(), maximumCuts.end(),
          [](const Lsv_KlCut &a, const Lsv_KlCut &b) { return a.size() < b.size(); })->size();
      maximumCuts.erase(std::remove_if(maximumCuts.begin(), maximumCuts.end(),
          [bestSize](const Lsv_KlCut &cut) { return cut.size() < bestSize; }),
          maximumCuts.end());
    }
    return true;
  }

private:
  void search(std::size_t begin, const CutList &parentLeaves)
  {
    if (roots.size() == static_cast<std::size_t>(l))
      return;

    // At index i, recurse on the high (include) branch. Advancing this loop
    // follows the low (exclude) branch, so recursion depth is at most l.
    for (std::size_t i = begin; i < nodes.size(); ++i)
    {
      const int id = nodes[i];
      roots.push_back(id);
      isRoot[id] = true;
      CutList nextLeaves;
      std::set<Cut> seenLeaves;
      for (const Cut &parent : parentLeaves)
        for (const Cut &nodeCut : cuts[id])
        {
          Cut merged;
          if (!mergeCuts(parent, nodeCut, k, merged) ||
              std::any_of(merged.begin(), merged.end(),
                           [this](int leaf) { return isRoot[leaf]; }) ||
              !seenLeaves.insert(merged).second)
            continue;

          // checkCandidate records legal cuts and retains partial candidates
          // only if future roots can still repair their missing conditions.
          if (checkCandidate(merged, i + 1))
            nextLeaves.push_back(std::move(merged));
        }
      if (!nextLeaves.empty())
        search(i + 1, nextLeaves);
      isRoot[id] = false;
      roots.pop_back();
    }
  }

  bool leafHasPiPath(int leaf)
  {
    ++piPathId;
    Cut pending{leaf};
    while (!pending.empty())
    {
      const int id = pending.back();
      pending.pop_back();
      if (piPathMarks[id] == piPathId || (id != leaf && leafMarks[id] == candidateId))
        continue;
      piPathMarks[id] = piPathId;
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

  bool checkCandidate(const Cut &leaves, std::size_t nextIndex)
  {
    ++candidateId;
    for (int id : leaves)
      leafMarks[id] = candidateId;

    // K2: stop at leaves; reaching an unblocked PI invalidates the cut.
    Cut interior;
    Cut pending = roots;
    while (!pending.empty())
    {
      const int id = pending.back();
      pending.pop_back();
      if (visitedMarks[id] == candidateId)
        continue;
      visitedMarks[id] = candidateId;
      if (leafMarks[id] == candidateId)
        continue;
      Abc_Obj_t *node = Abc_NtkObj(pNtk, id);
      if (Abc_ObjIsPi(node))
        return false;
      // Constants are neither leaves nor interior AND nodes.
      if (Abc_AigNodeIsConst(node))
        continue;
      if (!isRoot[id])
      {
        interior.push_back(id);
        interiorMarks[id] = candidateId;
      }
      Abc_Obj_t *fanin;
      int i;
      Abc_ObjForEachFanin(node, fanin, i)
        pending.push_back(Abc_ObjId(fanin));
    }

    bool legal = true;
    // Adding leaves cannot restore a blocked leaf-to-PI path. Root-to-leaf
    // reachability, however, may be restored by including a future root.
    for (int id : leaves)
    {
      if (!leafHasPiPath(id))
        return false;
      if (visitedMarks[id] != candidateId)
        legal = false;
    }

    // K4 failures may be repaired by roots later in topological order. An
    // existing interior cannot become a future root, and adding it as a leaf
    // would make that new leaf redundant (K2 already blocks all its PI paths).
    for (int id : interior)
    {
      Abc_Obj_t *fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(pNtk, id), fanout, i)
      {
        const int fanoutId = Abc_ObjId(fanout);
        if (interiorMarks[fanoutId] == candidateId || isRoot[fanoutId])
          continue;
        if (!Abc_AigNodeIsAnd(fanout) || lastDescendant[fanoutId] < nextIndex)
          return false;
        legal = false;
      }
    }

    if (legal)
    {
      Cut sortedRoots = roots;
      std::sort(sortedRoots.begin(), sortedRoots.end());
      std::sort(interior.begin(), interior.end());
      maximumCuts.push_back({std::move(sortedRoots), leaves, std::move(interior)});
    }
    return legal || (roots.size() < static_cast<std::size_t>(l) && nextIndex < nodes.size());
  }

  Abc_Ntk_t *pNtk;
  int k;
  int l;
  std::vector<Lsv_KlCut> &maximumCuts;
  CutTable cuts;
  Cut nodes;
  Cut roots;
  std::vector<char> isRoot;
  // Stamps avoid clearing O(network size) arrays for each candidate/leaf DFS.
  std::vector<std::size_t> leafMarks;
  std::vector<std::size_t> visitedMarks;
  std::vector<std::size_t> interiorMarks;
  std::vector<std::size_t> piPathMarks;
  std::vector<std::size_t> lastDescendant;
  std::size_t candidateId;
  std::size_t piPathId;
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
