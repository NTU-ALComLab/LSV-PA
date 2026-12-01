#include <algorithm>
#include <cstdint>
#include <set>
#include <utility>
#include <vector>

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/cnf/cnf.h"

extern "C" {
    Aig_Man_t *Abc_NtkToDar(Abc_Ntk_t *pNtk, int fExors, int fRegisters);
}

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);

static int Debug_Print(int level, const char * format, ...);
static unsigned long long TTOfCut(Abc_Obj_t *pObj, const std::vector<unsigned int> &cut);
static unsigned long long TTOfProjection(unsigned int cut_size, const long &pos);
static int Print_Cut(std::vector<std::vector<unsigned int>> &cuts);
static std::vector<std::vector<std::vector<unsigned int>>> CutEnumeration(Abc_Ntk_t *pNtk, int k);
static int Lsv_CommandCut_TT(Abc_Frame_t *pAbc, int argc, char **argv);
static DdNode* BddOfCut(DdManager *dd, Abc_Obj_t *pObj, const std::vector<unsigned int> &cut, int k);
static int Lsv_CommandCut_Bddsize(Abc_Frame_t * pAbc, int argc, char ** argv);
static int Lsv_CommandKL_Flex(Abc_Frame_t *pAbc, int argc, char **argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCut_TT, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCut_Bddsize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKL_Flex, 0);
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

int Lsv_CommandCut_TT(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }

    if (argc != 2) {
        Abc_Print(-1, "Usage: lsv_cut_tt <k>\n");
        return 1;
    }

    int k = atoi(argv[1]);
    if (k <= 0) {
        Abc_Print(-1, "k must be a positive integer.\n");
        return 1;
    }

    // check if the network is an AIG
    if (!Abc_NtkIsStrash(pNtk)) {
        Abc_Print(-1, "The network is not an AIG.\n");
        return 1;
    }

    // cut enumeration for each node in the network
    const auto &cuts_of_node = CutEnumeration(pNtk, k);

    // Evaluate the truth table for each cut
    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachNode(pNtk, pObj, i) {
        unsigned int id = Abc_ObjId(pObj);
        Debug_Print(2, "Evaluating truth tables for cuts of node %s (Id = %d)\n", Abc_ObjName(pObj), id);
        for (const auto &cut : cuts_of_node[id]) {
            unsigned long long tt = TTOfCut(pObj, cut);

            Abc_Print(2, "%d:", id);
            for (unsigned int cut_id : cut) {
                Abc_Print(2, " %d", cut_id);
            }
            Abc_Print(2, ": %llX\n", tt);
        }
    }

    return 0;
}

// Enumerate every cut of at most k leaves for each object, leaves ascending
std::vector<std::vector<std::vector<unsigned int>>> CutEnumeration(Abc_Ntk_t *pNtk, int k)
{
    std::vector<std::vector<std::vector<unsigned int>>> cutsOfNode(Abc_NtkObjNumMax(pNtk));

    // A CI has only its trivial cut
    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachCi(pNtk, pObj, i)
    {
        unsigned int id = Abc_ObjId(pObj);
        Debug_Print(2, "Primary input: Id = %d, name = %s\n", id, Abc_ObjName(pObj));
        cutsOfNode[id].push_back({id});
    }

    // A node has its trivial cut plus each distinct merge of fanin cuts within k leaves
    Abc_NtkForEachNode(pNtk, pObj, i)
    {
        unsigned int id = Abc_ObjId(pObj);
        int id0 = Abc_ObjFaninId0(pObj);
        int id1 = Abc_ObjFaninId1(pObj);
        Debug_Print(2, "Performing cut enumeration for node %s (Id = %d) with fanins: %d, %d\n", Abc_ObjName(pObj), id, id0, id1);

        std::vector<std::vector<unsigned int>> &cuts = cutsOfNode[id];
        cuts.push_back({id});
        for (const auto &cut0 : cutsOfNode[id0])
        {
            for (const auto &cut1 : cutsOfNode[id1])
            {
                std::vector<unsigned int> merged;
                std::set_union(cut0.begin(), cut0.end(), cut1.begin(), cut1.end(),
                               std::back_inserter(merged));
                if (merged.size() <= static_cast<size_t>(k) &&
                    std::find(cuts.begin(), cuts.end(), merged) == cuts.end())
                {
                    cuts.push_back(std::move(merged));
                }
            }
        }
        Debug_Print(2, "Total cuts found: %zu\n", cuts.size());
        Print_Cut(cuts);
    }
    return cutsOfNode;
}

static unsigned long long TTOfCut(Abc_Obj_t *pObj, const std::vector<unsigned int> &cut) {
    Debug_Print(2, "Computing truth table for node %d (%s) with cut", Abc_ObjId(pObj), Abc_ObjName(pObj));
    for (unsigned int id : cut) {
        Debug_Print(2, " %d", id);
    }
    Debug_Print(2, "\n"); 
    // Base case: if the cut contains the current node, return the truth table for the primary input
    unsigned int cut_size = cut.size();
    const auto &it = std::find(cut.begin(), cut.end(), Abc_ObjId(pObj));
    if (it != cut.end()) {
        unsigned int pos = cut.end() - it - 1;
        Debug_Print(2, "Node %s (Id = %d) is in the cut at position %d. Returning truth table for primary input.\n", Abc_ObjName(pObj), Abc_ObjId(pObj), pos);
        return TTOfProjection(cut_size, pos);
    }

    // Recursive case: compute the truth table for the fanins
    Abc_Obj_t *p0 = Abc_ObjFanin0(pObj);
    Abc_Obj_t *p1 = Abc_ObjFanin1(pObj);
    Debug_Print(2, "Computing truth table for fanin 0: %s (Id = %d).\n", Abc_ObjName(p0), Abc_ObjId(p0));
    unsigned long long tt0 = TTOfCut(p0, cut);
    Debug_Print(2, "tt0 = %llX\n", tt0);
    Debug_Print(2, "Computing truth table for fanin 1: %s (Id = %d).\n", Abc_ObjName(p1), Abc_ObjId(p1));
    unsigned long long tt1 = TTOfCut(p1, cut);
    Debug_Print(2, "tt1 = %llX\n", tt1);

    // Combine the truth tables based on the type of gate (AND in this case)
    unsigned long long result_tt = (Abc_ObjFaninC0(pObj) ? ~tt0 : tt0) & (Abc_ObjFaninC1(pObj) ? ~tt1 : tt1);
    if (cut_size < 6) {
        result_tt &= (1ULL << (1ULL << cut_size)) - 1; // Mask to keep only the relevant bits
    }
    Debug_Print(2, "Combined truth table: %llX\n", result_tt);
    return result_tt;
}

static unsigned long long TTOfProjection(unsigned int cut_size, const long &pos)
{
    // (2,0) -> 1010
    // (2,1) -> 1100
    unsigned long long tt = 0;
    for (unsigned long long i = 0; i < (1ULL << cut_size); ++i) {
        if ((i >> pos) & 1) {
            tt |= (1ULL << i);
        }
    }
    return tt;
}

static int Debug_Print(int level, const char * format, ...) {
    return 0; // Disable debug printing for now
    if (level > 2) return 0; // Only print debug messages for level <= 2
    va_list args;
    va_start(args, format);
    std::vprintf(format, args);
    va_end(args);
    return 0;
}

static int Print_Cut(std::vector<std::vector<unsigned int>> &cuts)
{
    for (const auto &cut : cuts)
    {
        Debug_Print(2, "  Cut: ");
        for (unsigned int id : cut)
        {
            Debug_Print(2, "%d ", id);
        }
        Debug_Print(2, "\n");
    }
    return 0;
}

int Lsv_CommandCut_Bddsize(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }

    if (argc != 2) {
        Abc_Print(-1, "Usage: lsv_cut_bddsize <k>\n");
        return 1;
    }

    int k = atoi(argv[1]);
    if (k <= 0) {
        Abc_Print(-1, "k must be a positive integer.\n");
        return 1;
    }

    // check if the network is an AIG
    if (!Abc_NtkIsStrash(pNtk)) {
        Abc_Print(-1, "The network is not an AIG.\n");
        return 1;
    }

    // cut enumeration for each node in the network
    const auto &cuts_of_node = CutEnumeration(pNtk, k);

    // Evaluate the BDD size for each cut
    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachNode(pNtk, pObj, i) {
        unsigned int id = Abc_ObjId(pObj);
        Debug_Print(2, "Evaluating BDD sizes for cuts of node %s (Id = %d)\n", Abc_ObjName(pObj), id);
        for (const auto &cut : cuts_of_node[id]) {
            DdManager * dd = Cudd_Init(k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
            // Compute the BDD for the cut
            DdNode *f = BddOfCut(dd, pObj, cut, k);
            int bdd_size = Cudd_DagSize(f); 
            Cudd_RecursiveDeref(dd, f);
            Cudd_Quit(dd);
            
            Abc_Print(2, "%d:", id);
            for (unsigned int cut_id : cut) {
                Abc_Print(2, " %d", cut_id);
            }
            Abc_Print(2, ": %d\n", bdd_size);
        }
    }
    return 0;
}

static DdNode* BddOfCut(DdManager *dd, Abc_Obj_t *pObj, const std::vector<unsigned int> &cut, int k) {
    // Base case: if the cut contains the current node, return the BDD for the primary input
    const auto &it = std::find(cut.begin(), cut.end(), Abc_ObjId(pObj));
    if (it != cut.end()) {
        unsigned int pos = it - cut.begin();
        DdNode *var_bdd = Cudd_bddIthVar(dd, pos);
        Cudd_Ref(var_bdd);
        return var_bdd;
    }

    // Recursive case: compute the BDD for the fanins
    Abc_Obj_t *p0 = Abc_ObjFanin0(pObj);
    Abc_Obj_t *p1 = Abc_ObjFanin1(pObj);
    DdNode *f0 = BddOfCut(dd, p0, cut, k);
    DdNode *f1 = BddOfCut(dd, p1, cut, k);

    // Combine the BDDs of the fanins
    f0 = Abc_ObjFaninC0(pObj) ? Cudd_Not(f0) : f0;
    f1 = Abc_ObjFaninC1(pObj) ? Cudd_Not(f1) : f1;
    DdNode *f = Cudd_bddAnd(dd, f0, f1);
    Cudd_Ref(f);
    Cudd_RecursiveDeref(dd, f0);
    Cudd_RecursiveDeref(dd, f1);

    return f;
}

struct KlCut {
    std::vector<unsigned int> V; // roots, ascending ID
    std::vector<unsigned int> U; // leaves, ascending ID
};

// True if two ascending lists share an element
static bool HasIntersection(const std::vector<unsigned int> &a,
                            const std::vector<unsigned int> &b) {
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] == b[j]) return true;
        if (a[i] < b[j]) ++i;
        else ++j;
    }
    return false;
}

// Set of object IDs that empties in constant time by advancing an epoch
class StampSet {
public:
    explicit StampSet(size_t n) : stamps(n, 0) {}

    void Clear() {
        if (++epoch == 0) {
            std::fill(stamps.begin(), stamps.end(), 0);
            epoch = 1;
        }
    }
    bool Contains(int id) const { return stamps[id] == epoch; }
    // Return false if id was already present
    bool Insert(int id) {
        if (stamps[id] == epoch) return false;
        stamps[id] = epoch;
        return true;
    }

private:
    std::vector<uint32_t> stamps;
    uint32_t epoch = 1;
};

// Find all maximum KL cuts with at most k leaves and l roots
class KlCutSearch {
public:
    KlCutSearch(Abc_Ntk_t *pNtk, const std::vector<Abc_Obj_t *> &nodes,
                const std::vector<std::vector<std::vector<unsigned int>>> &cutsOfNode, int k, int l)
        : pNtk(pNtk), nodes(nodes), k(k), l(l),
          leafCuts(Abc_NtkObjNumMax(pNtk)), sizeCuts(k + 1),
          leafBufs(l + 1), candBufs(l + 1),
          roleOf(Abc_NtkObjNumMax(pNtk), NONE), hasRole(Abc_NtkObjNumMax(pNtk)),
          seen(Abc_NtkObjNumMax(pNtk)), reached(Abc_NtkObjNumMax(pNtk)) {
        // Flatten nontrivial cuts in search order, by root position then cut order
        for (size_t i = 0; i < nodes.size(); ++i) {
            nodeStart.push_back(static_cast<int>(flatCuts.size()));
            unsigned int v = Abc_ObjId(nodes[i]);
            for (const auto &cut : cutsOfNode[v]) {
                if (cut.size() == 1 && cut[0] == v) continue; // leaves and roots must be disjoint
                flatCuts.push_back(&cut);
                flatPos.push_back(static_cast<int>(i));
            }
        }
        nodeStart.push_back(static_cast<int>(flatCuts.size()));

        // Index cuts by each leaf and by size, each list ascending
        for (size_t f = 0; f < flatCuts.size(); ++f) {
            for (unsigned int leaf : *flatCuts[f]) leafCuts[leaf].push_back(static_cast<int>(f));
            sizeCuts[flatCuts[f]->size()].push_back(static_cast<int>(f));
        }
        hits.assign(flatCuts.size(), 0);
    }

    // Return all maximum KL cuts in search order
    const std::vector<KlCut> &Run() {
        Search(0, {});
        return bestCuts;
    }

private:
    enum : uint8_t { NONE, LEAF, ROOT, INTERIOR };

    // Fixed inputs, nodes are in topological order
    Abc_Ntk_t *pNtk;
    const std::vector<Abc_Obj_t *> &nodes;
    int k, l;

    // Nontrivial cuts in search order with the node position of their root,
    // indexed by leaf and by size
    std::vector<const std::vector<unsigned int> *> flatCuts;
    std::vector<int> flatPos, nodeStart;
    std::vector<std::vector<int>> leafCuts, sizeCuts;
    std::vector<uint8_t> hits;
    std::vector<int> touched;

    // Per depth buffers so recursion does not allocate
    std::vector<std::vector<unsigned int>> leafBufs;
    std::vector<std::vector<int>> candBufs;

    // Scratch for CutSize
    std::vector<uint8_t> roleOf;
    StampSet hasRole, seen, reached;
    std::vector<int> stack;
    std::vector<unsigned int> interior;

    // Search state and results
    std::vector<unsigned int> curV;
    int maxSize = 0;
    std::vector<KlCut> bestCuts;
    std::set<std::pair<std::vector<unsigned int>, std::vector<unsigned int>>> bestSeen;

    // Add roots from node position startIdx on to curV, with curU as the current leaves
    void Search(int startIdx, const std::vector<unsigned int> &curU) {
        if (!curV.empty()) Record(curU);
        if (static_cast<int>(curV.size()) == l) return;

        std::vector<int> &cands = candBufs[curV.size()];
        Collect(startIdx, curU, cands);
        std::vector<unsigned int> &nextU = leafBufs[curV.size() + 1];
        for (int f : cands) {
            int i = flatPos[f];
            curV.push_back(Abc_ObjId(nodes[i]));
            nextU.clear();
            std::set_union(curU.begin(), curU.end(), flatCuts[f]->begin(), flatCuts[f]->end(),
                           std::back_inserter(nextU));
            if (!HasIntersection(curV, nextU)) Search(i + 1, nextU); // leaves and roots must be disjoint
            curV.pop_back();
        }
    }

    // Keep curV and curU if they form a KL cut of maximum size so far
    void Record(const std::vector<unsigned int> &curU) {
        int size = CutSize(curV, curU);
        if (size < 0 || size < maxSize) return;
        if (size > maxSize) {
            maxSize = size;
            bestCuts.clear();
            bestSeen.clear();
        }
        // The same pair can be reached through different cuts, keep it once
        if (bestSeen.insert({curV, curU}).second) bestCuts.push_back({curV, curU});
    }

    // Cuts of roots from node position startIdx on whose union with curU has at most k leaves, in search order
    void Collect(int startIdx, const std::vector<unsigned int> &curU, std::vector<int> &cands) {
        cands.clear();
        const int first = nodeStart[startIdx];
        if (curU.empty()) {
            for (int f = first; f < static_cast<int>(flatCuts.size()); ++f) cands.push_back(f);
            return;
        }
        auto from = [first](const std::vector<int> &list) {
            return std::lower_bound(list.begin(), list.end(), first);
        };
        const int room = k - static_cast<int>(curU.size());

        // Count leaves each cut shares with curU, it fits if its new leaves fit in the room left
        touched.clear();
        for (unsigned int u : curU) {
            for (auto it = from(leafCuts[u]); it != leafCuts[u].end(); ++it) {
                if (hits[*it]++ == 0) touched.push_back(*it);
            }
        }
        for (int f : touched) {
            if (static_cast<int>(flatCuts[f]->size()) - hits[f] <= room) cands.push_back(f);
        }

        // Cuts sharing no leaf with curU fit if small enough
        for (int size = 1; size <= room; ++size) {
            for (auto it = from(sizeCuts[size]); it != sizeCuts[size].end(); ++it) {
                if (hits[*it] == 0) cands.push_back(*it);
            }
        }

        for (int f : touched) hits[f] = 0;
        std::sort(cands.begin(), cands.end());
    }

    uint8_t Role(int id) const { return hasRole.Contains(id) ? roleOf[id] : NONE; }
    void SetRole(int id, uint8_t role) {
        hasRole.Insert(id);
        roleOf[id] = role;
    }

    // True if a CI is reachable below leaf u without passing another leaf
    bool ReachesPi(unsigned int u) {
        reached.Clear();
        Abc_Obj_t *pU = Abc_NtkObj(pNtk, u);
        stack.assign({Abc_ObjFaninId0(pU), Abc_ObjFaninId1(pU)});
        while (!stack.empty()) {
            int id = stack.back();
            stack.pop_back();
            if (Role(id) == LEAF || !reached.Insert(id)) continue;

            Abc_Obj_t *pNode = Abc_NtkObj(pNtk, id);
            if (Abc_ObjIsCi(pNode)) return true;
            if (Abc_ObjIsNode(pNode)) {
                stack.push_back(Abc_ObjFaninId0(pNode));
                stack.push_back(Abc_ObjFaninId1(pNode));
            }
        }
        return false;
    }

    // Return cut size, roots plus interior nodes, if K2 K3 K4 hold, otherwise -1
    int CutSize(const std::vector<unsigned int> &V, const std::vector<unsigned int> &U) {
        hasRole.Clear();
        seen.Clear();
        for (unsigned int u : U) SetRole(u, LEAF);
        for (unsigned int v : V) {
            SetRole(v, ROOT);
            seen.Insert(v);
        }

        // Check K2 and collect interior nodes by walking from roots toward PIs
        interior.clear();
        stack.assign(V.begin(), V.end());
        while (!stack.empty()) {
            int id = stack.back();
            stack.pop_back();
            if (Role(id) == LEAF) continue; // stop at leaf

            Abc_Obj_t *pNode = Abc_NtkObj(pNtk, id);
            if (Abc_ObjIsPi(pNode)) return -1; // reached a PI outside leaves, violates K2
            if (Role(id) == NONE) {
                SetRole(id, INTERIOR);
                interior.push_back(id);
            }
            for (int f : {Abc_ObjFaninId0(pNode), Abc_ObjFaninId1(pNode)}) {
                if (seen.Insert(f)) stack.push_back(f);
            }
        }

        // Every leaf must be reached from the roots
        for (unsigned int u : U) {
            if (!seen.Contains(u)) return -1;
        }

        // Check K4, interior fanouts must stay inside the cut
        for (unsigned int id : interior) {
            Abc_Obj_t *pNode = Abc_NtkObj(pNtk, id);
            Abc_Obj_t *pFanout;
            int i;
            Abc_ObjForEachFanout(pNode, pFanout, i) {
                uint8_t role = Role(Abc_ObjId(pFanout));
                if (role != ROOT && role != INTERIOR) return -1; // fanout escapes the cut, violates K4
            }
        }

        // Check K3, each leaf must lead to a PI avoiding other leaves
        for (unsigned int u : U) {
            if (!Abc_ObjIsPi(Abc_NtkObj(pNtk, u)) && !ReachesPi(u)) {
                return -1; // leaf is redundant, violates K3
            }
        }

        return static_cast<int>(V.size() + interior.size());
    }
};

// Miter with PIs for the CIs then the roots, and POs for the leaves then a diff output
// that is 1 when driving the roots from the new PIs changes any original PO
static Abc_Ntk_t *BuildKlMiter(Abc_Ntk_t *pNtk, const std::vector<Abc_Obj_t *> &nodes,
                               const KlCut &cut) {
    Abc_Ntk_t *pMiter = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
    Abc_NtkSetName(pMiter, Extra_UtilStrsav("kl_miter"));
    Abc_Aig_t *pMan = static_cast<Abc_Aig_t *>(pMiter->pManFunc);

    // Copy C is the original logic, copy Cp has the roots replaced by new PIs
    std::vector<Abc_Obj_t *> mapC(Abc_NtkObjNumMax(pNtk), nullptr), mapCp(mapC);
    mapC[0] = mapCp[0] = Abc_AigConst1(pMiter);

    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachCi(pNtk, pObj, i) {
        mapC[Abc_ObjId(pObj)] = mapCp[Abc_ObjId(pObj)] = Abc_NtkCreatePi(pMiter);
    }
    for (unsigned int v : cut.V) mapCp[v] = Abc_NtkCreatePi(pMiter);

    // Fanin k of pNode mapped into the given copy
    auto child = [](const std::vector<Abc_Obj_t *> &map, Abc_Obj_t *pNode, int k) {
        return Abc_ObjNotCond(map[Abc_ObjFaninId(pNode, k)], Abc_ObjFaninC(pNode, k));
    };
    for (Abc_Obj_t *pNode : nodes) {
        unsigned int id = Abc_ObjId(pNode);
        mapC[id] = Abc_AigAnd(pMan, child(mapC, pNode, 0), child(mapC, pNode, 1));
        if (!mapCp[id]) {
            mapCp[id] = Abc_AigAnd(pMan, child(mapCp, pNode, 0), child(mapCp, pNode, 1));
        }
    }

    for (unsigned int u : cut.U) Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), mapC[u]);
    Abc_Obj_t *pDiff = Abc_ObjNot(Abc_AigConst1(pMiter));
    Abc_NtkForEachPo(pNtk, pObj, i) {
        pDiff = Abc_AigOr(pMan, pDiff, Abc_AigXor(pMan, child(mapC, pObj, 0), child(mapCp, pObj, 0)));
    }
    Abc_ObjAddFanin(Abc_NtkCreatePo(pMiter), pDiff);
    return pMiter;
}

// Print the roots, the leaves, and for each leaf assignment the mask of root values
// that keep every PO unchanged, all values when the leaf assignment is unreachable
static void ComputeAndPrintFlexibility(Abc_Ntk_t *pNtk, const std::vector<Abc_Obj_t *> &nodes,
                                       const KlCut &cut) {
    const int n = static_cast<int>(cut.U.size());
    const int m = static_cast<int>(cut.V.size());
    const int numCis = Abc_NtkCiNum(pNtk);

    Abc_Ntk_t *pMiter = BuildKlMiter(pNtk, nodes, cut);
    Aig_Man_t *pAig = Abc_NtkToDar(pMiter, 0, 0);
    Abc_NtkDelete(pMiter);

    // Keep every PO as a free CNF variable so leaves and diff can be assumed
    Cnf_Dat_t *pCnf = Cnf_Derive(pAig, n + 1);
    sat_solver *pSat = static_cast<sat_solver *>(Cnf_DataWriteIntoSolver(pCnf, 1, 0));
    std::vector<int> varU, varP;
    for (int j = 0; j < n; ++j) varU.push_back(pCnf->pVarNums[Aig_ManCo(pAig, j)->Id]);
    for (int j = 0; j < m; ++j) varP.push_back(pCnf->pVarNums[Aig_ManCi(pAig, numCis + j)->Id]);
    const int varDiff = pCnf->pVarNums[Aig_ManCo(pAig, n)->Id];

    auto printIds = [](const std::vector<unsigned int> &ids) {
        for (size_t j = 0; j < ids.size(); ++j) Abc_Print(1, "%s%u", j ? " " : "", ids[j]);
        Abc_Print(1, ": ");
    };
    printIds(cut.V);
    printIds(cut.U);

    // Assume one literal per bit of val with the smallest ID as MSB
    std::vector<lit> assumps;
    auto assumeBits = [&](const std::vector<int> &vars, unsigned int val) {
        for (size_t j = 0; j < vars.size(); ++j) {
            int bit = (val >> (vars.size() - 1 - j)) & 1;
            assumps.push_back(Abc_Var2Lit(vars[j], !bit));
        }
    };
    auto isUnsat = [&]() {
        return sat_solver_solve(pSat, assumps.data(), assumps.data() + assumps.size(),
                                0, 0, 0, 0) == l_False;
    };

    const unsigned int numRootVals = 1U << m;
    const uint64_t allAllowed = numRootVals >= 64 ? ~0ULL : (1ULL << numRootVals) - 1;
    for (unsigned int uVal = 0; uVal < (1U << n); ++uVal) {
        assumps.clear();
        assumeBits(varU, uVal);

        uint64_t mask = allAllowed; // SDC, leaf assignment unreachable
        if (pSat && !isUnsat()) {
            mask = 0; // ODC, value allowed if outputs never differ
            for (unsigned int cVal = 0; cVal < numRootVals; ++cVal) {
                assumps.resize(n);
                assumeBits(varP, cVal);
                assumps.push_back(Abc_Var2Lit(varDiff, 0));
                if (isUnsat()) mask |= 1ULL << cVal;
            }
        }
        Abc_Print(1, "%s%llX", uVal ? " " : "", static_cast<unsigned long long>(mask));
    }
    Abc_Print(1, "\n");

    if (pSat) sat_solver_delete(pSat);
    Cnf_DataFree(pCnf);
    Aig_ManStop(pAig);
}

static int Lsv_CommandKL_Flex(Abc_Frame_t *pAbc, int argc, char **argv) {
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }

    if (argc != 3) {
        Abc_Print(-1, "Usage: lsv_kl_flex <k> <l>\n");
        return 1;
    }

    const int k = atoi(argv[1]);
    const int l = atoi(argv[2]);
    if (k <= 0 || l <= 0) {
        Abc_Print(-1, "k and l must be positive integers.\n");
        return 1;
    }

    if (!Abc_NtkIsStrash(pNtk)) {
        Abc_Print(-1, "The network is not an AIG.\n");
        return 1;
    }

    Debug_Print(2, "Running KL-Flex with k = %d and l = %d\n", k, l);

    // Internal nodes in ID order, which is topological in a strashed AIG
    std::vector<Abc_Obj_t *> nodes;
    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachNode(pNtk, pObj, i) {
        nodes.push_back(pObj);
    }

    // Find all maximum KL cuts, then print the flexibility of each
    const auto cutsOfNode = CutEnumeration(pNtk, k);
    KlCutSearch search(pNtk, nodes, cutsOfNode, k, l);
    for (const KlCut &cut : search.Run()) {
        ComputeAndPrintFlexibility(pNtk, nodes, cut);
    }

    return 0;
}
