#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/bsat/satSolver.h"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>

// The Lsv_CommandKLFlex was implemented with the help of ChatGPT.

static int Lsv_CommandPrintNodes(Abc_Frame_t *pAbc, int argc, char **argv);
static int Lsv_CommandCutTT(Abc_Frame_t *pAbc, int argc, char **argv);
static int Lsv_CommandCutBDD(Abc_Frame_t *pAbc, int argc, char **argv);
static int Lsv_CommandKLFlex(Abc_Frame_t *pAbc, int argc, char **argv);

struct Lsv_CutTT_t
{
    std::set<int> cut_i;
    uint64_t TT;
};

struct Lsv_CutBDD_t
{
    std::set<int> cut_i;
    DdNode *pBDD;
};

struct Lsv_KLCut_t
{
    std::set<int> U;
    std::set<int> V;
    std::set<int> interior;
    int size;
};

struct Lsv_KLContext_t
{
    Abc_Ntk_t *pNtk;
    int k;
    int l;

    std::vector<std::vector<std::vector<int>>> cuts;
    std::vector<int> roots;

    std::set<std::pair<std::vector<int>, std::vector<int>>> visited;

    std::vector<Lsv_KLCut_t> maxCuts;
    int maxSize;
};

void init(Abc_Frame_t *pAbc)
{
    Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
    Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTT, 0);
    Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBDD, 0);
    Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKLFlex, 0);
}

void destroy(Abc_Frame_t *pAbc)
{
}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct PackageRegistrationManager
{
    PackageRegistrationManager()
    {
        Abc_FrameAddInitializer(&frame_initializer);
    }
} lsvPackageRegistrationManager;

void Lsv_NtkPrintNodes(Abc_Ntk_t *pNtk)
{
    Abc_Obj_t *pObj;
    int i;
    Abc_NtkForEachNode(pNtk, pObj, i)
    {
        printf("Object Id = %d, name = %s\n", Abc_ObjId(pObj), Abc_ObjName(pObj));
        Abc_Obj_t *pFanin;
        int j;
        Abc_ObjForEachFanin(pObj, pFanin, j)
        {
            printf("  Fanin-%d: Id = %d, name = %s\n", j, Abc_ObjId(pFanin), Abc_ObjName(pFanin));
        }
        if (Abc_NtkHasSop(pNtk))
        {
            printf("The SOP of this node:\n%s", (char *)pObj->pData);
        }
    }
}

int Lsv_CommandPrintNodes(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    int c;
    Extra_UtilGetoptReset();
    while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF)
    {
        switch (c)
        {
        case 'h':
            goto usage;
        default:
            goto usage;
        }
    }
    if (!pNtk)
    {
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

void Lsv_NtkCutTT(Abc_Ntk_t *pNtk, int k)
{
    Abc_Obj_t *pObj;
    std::vector<std::vector<Lsv_CutTT_t>> data(Abc_NtkObjNum(pNtk));
    int i;

    Abc_NtkForEachObj(pNtk, pObj, i)
    {
        // all nodes have a cut of itself
        data[i].push_back(Lsv_CutTT_t{{i}, 2});

        // filter out non-nodes/POs
        if (!(Abc_ObjIsNode(pObj) || Abc_ObjIsPo(pObj)) || Abc_ObjFanoutNum(pObj) == 0)
            continue;

        // fanin nodes
        int fId0 = Abc_ObjFaninId0(pObj);
        int fId1 = Abc_ObjFaninId1(pObj);
        int fComp0 = Abc_ObjFaninC0(pObj);
        int fComp1 = Abc_ObjFaninC1(pObj);

        for (const Lsv_CutTT_t &data0 : data[fId0])
        {
            for (const Lsv_CutTT_t &data1 : data[fId1])
            {
                // union of cut_i
                std::set<int> newCut = data0.cut_i;
                newCut.insert(data1.cut_i.begin(), data1.cut_i.end());
                int cutCount = newCut.size();

                // cutoff greater feasible cuts
                if (cutCount > k)
                    continue;

                // get mappings for TT
                int j = cutCount;
                std::set<int> mapIndex0;
                std::set<int> mapIndex1;
                for (int cut : newCut)
                {
                    --j;
                    if (data0.cut_i.count(cut))
                        mapIndex0.insert(j);
                    if (data1.cut_i.count(cut))
                        mapIndex1.insert(j);
                }

                // generate TT
                uint64_t newTT = 0;
                for (int iTT = 0; iTT < (1 << cutCount); ++iTT)
                {
                    int iFaninTT0 = 0, iFaninTT1 = 0;

                    for (int bit = 0, map0 = 0, map1 = 0; bit < cutCount; ++bit)
                    {
                        bool iTTBit = (iTT >> bit) & 1;
                        if (mapIndex0.count(bit))
                            iFaninTT0 |= (iTTBit << (map0++));
                        if (mapIndex1.count(bit))
                            iFaninTT1 |= (iTTBit << (map1++));
                    }

                    newTT |= ((((data0.TT >> iFaninTT0) & 1) != fComp0) && (((data1.TT >> iFaninTT1) & 1) != fComp1))
                             << iTT;
                }

                // record result
                data[i].push_back(Lsv_CutTT_t{newCut, newTT});
            }
        }

        // output result
        for (const Lsv_CutTT_t &result : data[i])
        {
            printf("%d : ", i);
            for (int cut : result.cut_i)
                printf("%d ", cut);
            printf(": %llX\n", result.TT);
        }
    }
}

int Lsv_CommandCutTT(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    if (argc != 2)
    {
        Abc_Print(-2, "usage: lsv_cut_tt <k>\n");
        Abc_Print(-2, "\t        generates the k-feasible cut truth table\n");
        Abc_Print(-2, "\t <k>  : k-feasible cut, must be a positive integer\n");
        return 1;
    }

    int k = std::atoi(argv[1]);

    if (k < 1)
    {
        Abc_Print(-1, "Must be a positive integer.\n");
        return 1;
    }
    if (k > 6)
    {
        Abc_Print(-1, "Unable to enumerate k greater than 6.\n");
        return 1;
    }
    if (!pNtk)
    {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }
    if (Abc_NtkIsStrash(pNtk) != 1)
    {
        Abc_Print(-1, "Network not strashed.\n");
        return 1;
    }

    Lsv_NtkCutTT(pNtk, k);
    return 0;
}

void Lsv_NtkCutBDD(Abc_Ntk_t *pNtk, int k)
{
    Abc_Obj_t *pObj;
    DdManager *dd = Cudd_Init(k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
    std::vector<std::vector<Lsv_CutBDD_t>> data(Abc_NtkObjNum(pNtk));
    int i;
    Cudd_AutodynDisable(dd);

    if (dd == NULL)
        return;

    Abc_NtkForEachObj(pNtk, pObj, i)
    {
        // all nodes have a cut of itself
        data[i].push_back(Lsv_CutBDD_t{{i}, Cudd_bddIthVar(dd, 0)});
        Cudd_Ref(data[i][0].pBDD);

        // filter out non-nodes/POs
        if (!(Abc_ObjIsNode(pObj) || Abc_ObjIsPo(pObj)) || Abc_ObjFanoutNum(pObj) == 0)
            continue;

        // fanin nodes
        int fId0 = Abc_ObjFaninId0(pObj);
        int fId1 = Abc_ObjFaninId1(pObj);
        int fComp0 = Abc_ObjFaninC0(pObj);
        int fComp1 = Abc_ObjFaninC1(pObj);

        for (const Lsv_CutBDD_t &data0 : data[fId0])
        {
            for (const Lsv_CutBDD_t &data1 : data[fId1])
            {
                // union of cut_i
                std::set<int> newCut = data0.cut_i;
                newCut.insert(data1.cut_i.begin(), data1.cut_i.end());
                int cutCount = newCut.size();

                // cutoff greater feasible cuts
                if (cutCount > k)
                    continue;

                // get mappings for TT
                int j = 0, m0 = 0, m1 = 0;
                int mapIndex0[k];
                int mapIndex1[k];
                for (int cut : newCut)
                {
                    if (data0.cut_i.count(cut))
                        mapIndex0[m0++] = j;
                    if (data1.cut_i.count(cut))
                        mapIndex1[m1++] = j;
                    ++j;
                }

                // generates BDD
                DdNode *bdd0 = Cudd_bddPermute(dd, data0.pBDD, mapIndex0);
                DdNode *bdd1 = Cudd_bddPermute(dd, data1.pBDD, mapIndex1);
                Cudd_Ref(bdd0);
                Cudd_Ref(bdd1);
                if (fComp0)
                    bdd0 = Cudd_Not(bdd0);
                if (fComp1)
                    bdd1 = Cudd_Not(bdd1);
                DdNode *newBdd = Cudd_bddAnd(dd, bdd0, bdd1);
                Cudd_Ref(newBdd);
                Cudd_RecursiveDeref(dd, Cudd_Regular(bdd0));
                Cudd_RecursiveDeref(dd, Cudd_Regular(bdd1));

                // register data
                data[i].push_back(Lsv_CutBDD_t{newCut, newBdd});
            }
        }

        // output result
        for (const Lsv_CutBDD_t &result : data[i])
        {
            printf("%d : ", i);
            for (int cut : result.cut_i)
                printf("%d ", cut);
            printf(": %d\n", Cudd_DagSize(result.pBDD));
        }
    }

    Cudd_Quit(dd);
}

int Lsv_CommandCutBDD(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);
    if (argc != 2)
    {
        Abc_Print(-2, "usage: lsv_cut_bddsize <k>\n");
        Abc_Print(-2, "\t        generates the k-feasible cut bdd size\n");
        Abc_Print(-2, "\t <k>  : k-feasible cut, must be a positive integer\n");
        return 1;
    }

    int k = std::atoi(argv[1]);

    if (k < 1)
    {
        Abc_Print(-1, "Must be a positive integer.\n");
        return 1;
    }
    if (!pNtk)
    {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }
    if (Abc_NtkIsStrash(pNtk) != 1)
    {
        Abc_Print(-1, "Network not strashed.\n");
        return 1;
    }

    Lsv_NtkCutBDD(pNtk, k);
    return 0;
}

void Lsv_KLEnumCutTT(Abc_Ntk_t *pNtk, int k, std::vector<std::vector<std::vector<int>>> &data)
{
    data.resize(Abc_NtkObjNum(pNtk));

    // Constant-one node: empty cut.
    Abc_Obj_t *pConst = Abc_AigConst1(pNtk);
    int constId = Abc_ObjId(pConst);

    data[constId].push_back(std::vector<int>());

    // Primary inputs: singleton cuts.
    Abc_Obj_t *pObj;
    int i;

    Abc_NtkForEachPi(pNtk, pObj, i)
    {
        data[Abc_ObjId(pObj)].push_back(std::vector<int>(1, Abc_ObjId(pObj)));
    }

    // Process internal nodes in topological order.
    Vec_Ptr_t *vNodes = Abc_NtkDfs(pNtk, 0);

    Vec_PtrForEachEntry(Abc_Obj_t *, vNodes, pObj, i)
    {
        int id = Abc_ObjId(pObj);

        // The node itself is always a valid singleton cut.
        data[id].push_back(std::vector<int>(1, id));

        int id0 = Abc_ObjFaninId0(pObj);
        int id1 = Abc_ObjFaninId1(pObj);

        std::set<std::vector<int>> uniqueCuts;

        uniqueCuts.insert(data[id].begin(), data[id].end());

        for (const std::vector<int> &cut0 : data[id0])
        {
            for (const std::vector<int> &cut1 : data[id1])
            {
                std::vector<int> newCut;

                std::set_union(cut0.begin(), cut0.end(), cut1.begin(), cut1.end(), std::back_inserter(newCut));

                if ((int)newCut.size() <= k)
                    uniqueCuts.insert(newCut);
            }
        }

        data[id].assign(uniqueCuts.begin(), uniqueCuts.end());
    }

    Vec_PtrFree(vNodes);
}

int Lsv_KLCheckK2(Abc_Ntk_t *pNtk, const std::set<int> &U, const std::set<int> &V, std::set<int> *pInterior)
{
    int nObjs = Abc_NtkObjNum(pNtk);

    std::vector<unsigned char> visited(nObjs, 0);
    std::vector<int> stack;

    if (pInterior)
        pInterior->clear();

    for (int root : V)
        stack.push_back(root);

    while (!stack.empty())
    {
        int id = stack.back();
        stack.pop_back();

        // Stop at leaves.
        if (U.count(id))
            continue;

        if (visited[id])
            continue;

        visited[id] = 1;

        Abc_Obj_t *pObj = Abc_NtkObj(pNtk, id);

        // A PI reached without crossing a leaf violates K2.
        if (Abc_ObjIsPi(pObj))
            return 0;

        // Constants terminate paths but are not PIs.
        if (Abc_AigNodeIsConst(pObj))
            continue;

        // All other traversed nodes must be internal AND nodes.
        if (!Abc_ObjIsNode(pObj))
            return 0;

        if (pInterior && !V.count(id))
            pInterior->insert(id);

        Abc_Obj_t *pFanin;
        int i;

        Abc_ObjForEachFanin(pObj, pFanin, i) stack.push_back(Abc_ObjId(pFanin));
    }

    return 1;
}

int Lsv_KLValidate(Abc_Ntk_t *pNtk, const std::set<int> &U, const std::set<int> &V, std::set<int> &interior)
{
    // K1: nonempty V and disjoint U, V.
    if (V.empty())
        return 0;

    for (int v : V)
    {
        if (U.count(v))
            return 0;

        Abc_Obj_t *pObj = Abc_NtkObj(pNtk, v);

        if (!Abc_ObjIsNode(pObj))
            return 0;
    }

    // K2: every root-to-PI path crosses U.
    if (!Lsv_KLCheckK2(pNtk, U, V, &interior))
        return 0;

    // K3: every leaf must be necessary.
    for (int u : U)
    {
        std::set<int> reducedU = U;
        reducedU.erase(u);

        // If K2 still holds, this leaf is redundant.
        if (Lsv_KLCheckK2(pNtk, reducedU, V, NULL))
            return 0;
    }

    // K4: every fanout of an interior node must be
    // either another interior node or a root.
    for (int id : interior)
    {
        Abc_Obj_t *pObj = Abc_NtkObj(pNtk, id);
        Abc_Obj_t *pFanout;
        int i;

        Abc_ObjForEachFanout(pObj, pFanout, i)
        {
            int fanoutId = Abc_ObjId(pFanout);

            if (!interior.count(fanoutId) && !V.count(fanoutId))
                return 0;
        }
    }

    return 1;
}

void Lsv_KLRecord(Lsv_KLContext_t *pCtx, const std::set<int> &U, const std::set<int> &V)
{
    std::vector<int> keyU(U.begin(), U.end());
    std::vector<int> keyV(V.begin(), V.end());

    std::pair<std::vector<int>, std::vector<int>> key(keyU, keyV);

    // Avoid repeated validation of the same KL cut.
    if (!pCtx->visited.insert(key).second)
        return;

    std::set<int> interior;

    if (!Lsv_KLValidate(pCtx->pNtk, U, V, interior))
        return;

    int size = (int)V.size() + (int)interior.size();

    Lsv_KLCut_t cut;
    cut.U = U;
    cut.V = V;
    cut.interior = interior;
    cut.size = size;

    if (size > pCtx->maxSize)
    {
        pCtx->maxSize = size;
        pCtx->maxCuts.clear();
        pCtx->maxCuts.push_back(cut);
    }
    else if (size == pCtx->maxSize)
    {
        pCtx->maxCuts.push_back(cut);
    }
}

void Lsv_KLEnumRootCuts(Lsv_KLContext_t *pCtx, const std::vector<int> &roots, int index, const std::set<int> &currentU)
{
    if ((int)currentU.size() > pCtx->k)
        return;

    if (index == (int)roots.size())
    {
        Lsv_KLRecord(pCtx, currentU, std::set<int>(roots.begin(), roots.end()));
        return;
    }

    int root = roots[index];

    for (const std::vector<int> &cut : pCtx->cuts[root])
    {
        std::set<int> newU = currentU;

        for (int leaf : cut)
            newU.insert(leaf);

        if ((int)newU.size() > pCtx->k)
            continue;

        // A root cannot simultaneously be a leaf.
        bool valid = true;

        for (int r : roots)
        {
            if (newU.count(r))
            {
                valid = false;
                break;
            }
        }

        if (!valid)
            continue;

        Lsv_KLEnumRootCuts(pCtx, roots, index + 1, newU);
    }
}

void Lsv_KLEnumRoots(Lsv_KLContext_t *pCtx, int start, std::vector<int> &roots)
{
    if (!roots.empty())
    {
        Lsv_KLEnumRootCuts(pCtx, roots, 0, std::set<int>());
    }

    if ((int)roots.size() == pCtx->l)
        return;

    int nRoots = (int)pCtx->roots.size();

    for (int i = start; i < nRoots; ++i)
    {
        roots.push_back(pCtx->roots[i]);

        Lsv_KLEnumRoots(pCtx, i + 1, roots);

        roots.pop_back();
    }
}

int Lsv_SatAddAnd(sat_solver *pSat, int z, lit a, lit b)
{
    lit Lits[3];

    // z -> a: (~z | a)
    Lits[0] = toLitCond(z, 1);
    Lits[1] = a;

    if (!sat_solver_addclause(pSat, Lits, Lits + 2))
        return 0;

    // z -> b: (~z | b)
    Lits[0] = toLitCond(z, 1);
    Lits[1] = b;

    if (!sat_solver_addclause(pSat, Lits, Lits + 2))
        return 0;

    // (a & b) -> z: (z | ~a | ~b)
    Lits[0] = a ^ 1;
    Lits[1] = b ^ 1;
    Lits[2] = toLitCond(z, 0);

    if (!sat_solver_addclause(pSat, Lits, Lits + 3))
        return 0;

    return 1;
}

int Lsv_SatAddXor(sat_solver *pSat, int z, lit a, lit b)
{
    lit Lits[3];

    // a=0, b=0 -> z=0
    Lits[0] = a;
    Lits[1] = b;
    Lits[2] = toLitCond(z, 1);

    if (!sat_solver_addclause(pSat, Lits, Lits + 3))
        return 0;

    // a=1, b=1 -> z=0
    Lits[0] = a ^ 1;
    Lits[1] = b ^ 1;
    Lits[2] = toLitCond(z, 1);

    if (!sat_solver_addclause(pSat, Lits, Lits + 3))
        return 0;

    // a=0, b=1 -> z=1
    Lits[0] = a;
    Lits[1] = b ^ 1;
    Lits[2] = toLitCond(z, 0);

    if (!sat_solver_addclause(pSat, Lits, Lits + 3))
        return 0;

    // a=1, b=0 -> z=1
    Lits[0] = a ^ 1;
    Lits[1] = b;
    Lits[2] = toLitCond(z, 0);

    if (!sat_solver_addclause(pSat, Lits, Lits + 3))
        return 0;

    return 1;
}

sat_solver *Lsv_KLBuildSat(Abc_Ntk_t *pNtk, const Lsv_KLCut_t &cut, int &muVar, std::vector<int> &leafVars,
                           std::vector<int> &rootVars)
{
    int nObjs = Abc_NtkObjNum(pNtk);

    sat_solver *pSat = sat_solver_new();

    if (!pSat)
        return NULL;

    std::vector<int> origVar(nObjs, -1);
    std::vector<int> modVar(nObjs, -1);

    std::vector<lit> origSig(nObjs, -1);
    std::vector<lit> modSig(nObjs, -1);

    std::vector<unsigned char> isRoot(nObjs, 0);

    for (int id : cut.V)
        isRoot[id] = 1;

    // Create a SAT variable representing constant 1.
    int constVar = sat_solver_addvar(pSat);

    lit constLit = toLitCond(constVar, 0);

    if (!sat_solver_addclause(pSat, &constLit, &constLit + 1))
    {
        sat_solver_delete(pSat);
        return NULL;
    }

    int constId = Abc_ObjId(Abc_AigConst1(pNtk));

    origSig[constId] = constLit;
    modSig[constId] = constLit;

    // Allocate shared variables for primary inputs.
    Abc_Obj_t *pObj;
    int i;

    Abc_NtkForEachPi(pNtk, pObj, i)
    {
        int id = Abc_ObjId(pObj);

        int var = sat_solver_addvar(pSat);

        origVar[id] = var;
        modVar[id] = var;

        origSig[id] = toLitCond(var, 0);
        modSig[id] = origSig[id];
    }

    // Obtain topological order.
    Vec_Ptr_t *vNodes = Abc_NtkDfs(pNtk, 0);

    // Allocate variables before adding gate constraints.
    Vec_PtrForEachEntry(Abc_Obj_t *, vNodes, pObj, i)
    {
        int id = Abc_ObjId(pObj);

        origVar[id] = sat_solver_addvar(pSat);
        origSig[id] = toLitCond(origVar[id], 0);

        // In the modified circuit, root signals are replaced
        // by independent primary inputs.
        modVar[id] = sat_solver_addvar(pSat);
        modSig[id] = toLitCond(modVar[id], 0);
    }

    // Encode the original and modified AIG.
    Vec_PtrForEachEntry(Abc_Obj_t *, vNodes, pObj, i)
    {
        int id = Abc_ObjId(pObj);

        int fId0 = Abc_ObjFaninId0(pObj);
        int fId1 = Abc_ObjFaninId1(pObj);

        lit origFanin0 = origSig[fId0] ^ Abc_ObjFaninC0(pObj);
        lit origFanin1 = origSig[fId1] ^ Abc_ObjFaninC1(pObj);

        // Original circuit.
        if (!Lsv_SatAddAnd(pSat, origVar[id], origFanin0, origFanin1))
        {
            Vec_PtrFree(vNodes);
            sat_solver_delete(pSat);
            return NULL;
        }

        // A root's modified output is its replacement variable.
        // Its original gate function is not used by the modified
        // circuit's fanouts.
        if (isRoot[id])
            continue;
        lit modFanin0 = modSig[fId0] ^ Abc_ObjFaninC0(pObj);
        lit modFanin1 = modSig[fId1] ^ Abc_ObjFaninC1(pObj);

        if (!Lsv_SatAddAnd(pSat, modVar[id], modFanin0, modFanin1))
        {
            Vec_PtrFree(vNodes);
            sat_solver_delete(pSat);
            return NULL;
        }
    }

    Vec_PtrFree(vNodes);

    // Expose root replacement variables in ascending ID order.
    rootVars.clear();

    for (int id : cut.V)
        rootVars.push_back(modVar[id]);

    // Expose leaf variables in ascending ID order.
    leafVars.clear();

    for (int id : cut.U)
        leafVars.push_back(origVar[id]);

    // Construct the miter:
    // mu = OR(PO_original XOR PO_modified).
    std::vector<lit> diffs;

    Abc_Obj_t *pPo;
    Abc_NtkForEachPo(pNtk, pPo, i)
    {
        int fId = Abc_ObjFaninId0(pPo);
        int fCompl = Abc_ObjFaninC0(pPo);

        lit a = origSig[fId] ^ fCompl;
        lit b = modSig[fId] ^ fCompl;

        int diffVar = sat_solver_addvar(pSat);

        if (!Lsv_SatAddXor(pSat, diffVar, a, b))
        {
            sat_solver_delete(pSat);
            return NULL;
        }

        diffs.push_back(toLitCond(diffVar, 0));
    }

    muVar = sat_solver_addvar(pSat);

    lit muLit = toLitCond(muVar, 0);

    if (diffs.empty())
    {
        lit falseLit = muLit ^ 1;

        if (!sat_solver_addclause(pSat, &falseLit, &falseLit + 1))
        {
            sat_solver_delete(pSat);
            return NULL;
        }
    }
    else
    {
        // diff[i] -> mu.
        for (lit d : diffs)
        {
            lit clause[2] = {d ^ 1, muLit};

            if (!sat_solver_addclause(pSat, clause, clause + 2))
            {
                sat_solver_delete(pSat);
                return NULL;
            }
        }

        // mu -> OR(diff[i]).
        std::vector<lit> clause;

        clause.push_back(muLit ^ 1);

        for (lit d : diffs)
            clause.push_back(d);

        if (!sat_solver_addclause(pSat, clause.data(), clause.data() + clause.size()))
        {
            sat_solver_delete(pSat);
            return NULL;
        }
    }

    return pSat;
}

int Lsv_KLComputeFlex(Abc_Ntk_t *pNtk, const Lsv_KLCut_t &cut, std::vector<unsigned int> &flex)
{
    int n = (int)cut.U.size();
    int m = (int)cut.V.size();

    int muVar;

    std::vector<int> leafVars;
    std::vector<int> rootVars;

    sat_solver *pSat = Lsv_KLBuildSat(pNtk, cut, muVar, leafVars, rootVars);

    if (!pSat)
        return 0;

    int nLeafAssignments = 1 << n;
    int nRootAssignments = 1 << m;

    flex.assign(nLeafAssignments, 0);

    for (int u = 0; u < nLeafAssignments; ++u)
    {
        std::vector<lit> assumptions;

        // Fix U = u.
        for (int j = 0; j < n; ++j)
        {
            int bit = (u >> (n - 1 - j)) & 1;

            assumptions.push_back(toLitCond(leafVars[j], !bit));
        }

        // Query whether U = u is realizable.
        int status = sat_solver_solve(pSat, assumptions.data(), assumptions.data() + assumptions.size(), 0, 0, 0, 0);

        if (status == l_False)
        {
            // No PI assignment produces u.
            // Every root assignment is allowed.
            flex[u] = (1u << nRootAssignments) - 1;
            continue;
        }

        if (status != l_True)
        {
            sat_solver_delete(pSat);
            return 0;
        }

        // Check every possible root assignment.
        for (int c = 0; c < nRootAssignments; ++c)
        {
            std::vector<lit> query = assumptions;

            // Fix V = c in the modified circuit.
            for (int j = 0; j < m; ++j)
            {
                int bit = (c >> (m - 1 - j)) & 1;

                query.push_back(toLitCond(rootVars[j], !bit));
            }

            // Force the miter output to 1.
            query.push_back(toLitCond(muVar, 0));

            status = sat_solver_solve(pSat, query.data(), query.data() + query.size(), 0, 0, 0, 0);

            if (status == l_False)
            {
                // No observable difference: c is allowed.
                flex[u] |= (1u << c);
            }
            else if (status != l_True)
            {
                sat_solver_delete(pSat);
                return 0;
            }
        }
    }

    sat_solver_delete(pSat);

    return 1;
}

int Lsv_CommandKLFlex(Abc_Frame_t *pAbc, int argc, char **argv)
{
    Abc_Ntk_t *pNtk = Abc_FrameReadNtk(pAbc);

    if (argc != 3)
    {
        Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
        Abc_Print(-2, "\t<k> : maximum number of leaves (2-6)\n");
        Abc_Print(-2, "\t<l> : maximum number of roots (1-4)\n");
        return 1;
    }

    char *endK;
    char *endL;

    long kLong = std::strtol(argv[1], &endK, 10);
    long lLong = std::strtol(argv[2], &endL, 10);

    if (*argv[1] == '\0' || *endK != '\0' || *argv[2] == '\0' || *endL != '\0' || kLong < 2 || kLong > 6 || lLong < 1 ||
        lLong > 4)
    {
        Abc_Print(-1, "Invalid k or l.\n");
        return 1;
    }

    if (!pNtk)
    {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }

    if (!Abc_NtkIsStrash(pNtk))
    {
        Abc_Print(-1, "Network not strashed.\n");
        return 1;
    }

    Lsv_KLContext_t ctx;

    ctx.pNtk = pNtk;
    ctx.k = (int)kLong;
    ctx.l = (int)lLong;
    ctx.maxSize = -1;

    // Step 1: Enumerate k-feasible cuts.
    Lsv_KLEnumCutTT(pNtk, ctx.k, ctx.cuts);

    // Step 2: Collect all internal AND nodes as possible roots.
    Abc_Obj_t *pObj;
    int i;

    Abc_NtkForEachNode(pNtk, pObj, i) ctx.roots.push_back(Abc_ObjId(pObj));

    std::sort(ctx.roots.begin(), ctx.roots.end());

    // Step 3: Enumerate all root combinations and validate KL cuts.
    std::vector<int> roots;

    Lsv_KLEnumRoots(&ctx, 0, roots);

    // Step 4: Compute and print flexibility of maximum KL cuts.
    for (const Lsv_KLCut_t &cut : ctx.maxCuts)
    {
        std::vector<unsigned int> flex;

        if (!Lsv_KLComputeFlex(pNtk, cut, flex))
        {
            Abc_Print(-1, "Failed to compute KL flexibility.\n");
            return 1;
        }

        // Print roots.
        bool first = true;

        for (int v : cut.V)
        {
            if (!first)
                printf(" ");

            printf("%d", v);
            first = false;
        }

        printf(":");

        // Print leaves.
        for (int u : cut.U)
            printf(" %d", u);

        printf(":");

        // Print flexibility masks.
        for (unsigned int mask : flex)
            printf(" %X", mask);

        printf("\n");
    }

    return 0;
}
