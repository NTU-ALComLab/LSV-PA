#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"


#include <vector>
#include <map>
#include <set>
#include <algorithm>


static int Lsv_PA2_Command_kl_flex (Abc_Frame_t* pAbc, int argc, char** argv);

void init_PA2(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_PA2_Command_kl_flex , 0);
}

void destroy_PA2(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer_PA2 = {init_PA2, destroy_PA2};

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer_PA2); }
} lsv_PA2_PackageRegistrationManager;






using Cut = std::vector<int>; 

using KLCut = std::pair<std::vector<int>, std::vector<int>>;
// first = V
// second = U

void printCut(const Cut & cut) {
    for (size_t i = 0; i < cut.size(); ++i) {
        if (i > 0) printf(" ");
        printf("%d", cut[i]);
    }
}

void printKLCut(const KLCut & cut){
    for (int i = 0; i<cut.first.size(); i++){
        if (i != 0) printf(" ");
        printf("%d", cut.first[i]);
    }
    printf(":");
    for (int i = 0; i<cut.second.size(); i++){
        printf(" %d", cut.second[i]);
    }
}


// Vérifie si cutA est un sous-ensemble de cutB (les deux sont triés)
bool isSubset(const Cut & cutA, const Cut & cutB) {
    return std::includes(cutB.begin(), cutB.end(), cutA.begin(), cutA.end());
}

// Fusionne deux coupures triées et supprime les doublons
bool mergeCuts(const Cut & c0, const Cut & c1, int k, Cut & merged) {
    merged.clear();
    merged.reserve(c0.size() + c1.size());
    std::set_union(c0.begin(), c0.end(), c1.begin(), c1.end(), std::back_inserter(merged));
    return static_cast<int>(merged.size()) <= k;
}

// Énumère toutes les k-coupures (irréductibles / minimales) pour chaque noeud d'un AIG strashé
std::map<int, std::vector<Cut>> enumerateAllKCuts(Abc_Ntk_t * pNtk, int k) {
    std::map<int, std::vector<Cut>> nodeCuts;

    Abc_Obj_t * pObj;
    int i;

    // Coupure triviale {id} pour les entrées primaires (PI) et constantes
    Abc_NtkForEachPi(pNtk, pObj, i) {
        int id = Abc_ObjId(pObj);
        nodeCuts[id] = { Cut{id} };
    }

    // Parcours topologique des noeuds internes AIG
    Abc_NtkForEachNode(pNtk, pObj, i) {
        int id = Abc_ObjId(pObj);
        std::vector<Cut> candidates;

        // Coupure triviale {id}
        candidates.push_back(Cut{id});

        Abc_Obj_t * pFan0 = Abc_ObjFanin0(pObj);
        Abc_Obj_t * pFan1 = Abc_ObjFanin1(pObj);
        int id0 = Abc_ObjId(pFan0);
        int id1 = Abc_ObjId(pFan1);

        const auto & cuts0 = nodeCuts[id0];
        const auto & cuts1 = nodeCuts[id1];

        Cut merged;
        for (const auto & c0 : cuts0) {
            for (const auto & c1 : cuts1) {
                if (mergeCuts(c0, c1, k, merged)) {
                    candidates.push_back(merged);
                }
            }
        }

        // Déduplication en préservant l'ordre de génération (coupure triviale d'abord, puis fusions)
        std::vector<Cut> uniqueCuts;
        std::set<Cut> seen;
        for (const auto & c : candidates) {
            if (seen.insert(c).second) {
                uniqueCuts.push_back(c);
            }
        }

        nodeCuts[id] = std::move(uniqueCuts);
    }

    return nodeCuts;
}

std::vector<std::vector<int>> every_subset_smaller_than_n(const std::vector<int>& s, int n) {
    std::vector<std::vector<int>> result;
    if (n <= 0 || s.empty()) return result;

    std::vector<std::vector<int>> prevLevel = {{}};

    for (int t = 1; t <= n && t <= s.size(); ++t) {
        std::vector<std::vector<int>> currLevel;

        for (const auto& subset : prevLevel) {
            int start = 0;
            if (!subset.empty()) {
                while (s[start] != subset.back()) start++;
                start++;
            }

            for (int i = start; i < s.size(); ++i) {
                std::vector<int> newSubset = subset;
                newSubset.push_back(s[i]);
                currLevel.push_back(newSubset);
                result.push_back(newSubset); 
            }
        }
        prevLevel = move(currLevel);
    }
    return result;
}

// compute v1 ∩ v2 == ∅, v1 and v2 have to be sorted
bool has_intersection(const std::vector<int>& v1, const std::vector<int>& v2) {
    auto it1 = v1.begin();
    auto it2 = v2.begin();

    while (it1 != v1.end() && it2 != v2.end()) {
        if (*it1 < *it2) {
            ++it1;
        } else if (*it2 < *it1) {
            ++it2;
        } else {
            return true; 
        }
    }
    return false;
}

void every_combination_of_kcuts(std::map<int, std::vector<Cut>> & allCuts, std::vector<int> & nodes, int k, int index, KLCut & current, std::vector<KLCut> & result) {
    if (index == nodes.size()) {
        if (current.second.size() <= k){
            result.push_back(current);
        }
        return;
    }

    KLCut save_current;
    copy(current.second.begin(), current.second.end(), back_inserter(save_current.second));

    for (int i = 0; i<(allCuts[nodes[index]]).size(); i++){
        mergeCuts(save_current.second, allCuts[nodes[index]][i], k, current.second);
        // check K1     if current.first ∩ current.second == ∅ : recursion
        if (!has_intersection(current.first, current.second)) {
            every_combination_of_kcuts(allCuts, nodes, k, index + 1, current, result);   
        }        
        copy(save_current.second.begin(), save_current.second.end(), back_inserter(current.second));
    }
}

bool parcours_k2(Abc_Ntk_t * pNtk, KLCut & cut, Abc_Obj_t * pNode, std::vector<int> & computed_interior){
    if (!Abc_NodeIsTravIdCurrent(pNode)){
        std::vector<int> v;
        v.push_back(Abc_ObjId(pNode));
        if (has_intersection(v, cut.second)){
            Abc_NodeSetTravIdCurrent(pNode); // usefull for K3
            return true;
        }
        else{
            if (Abc_ObjIsPi(pNode)){
                return false;
            }
            else {
                // check that pNode is not in V before adding it to the interior
                if(!has_intersection(v, cut.first)){
                    computed_interior.push_back(Abc_ObjId(pNode));
                }
                Abc_NodeSetTravIdCurrent(pNode);

                Abc_Obj_t * pFanin;
                int i;
                bool result = true;
                Abc_ObjForEachFanin(pNode, pFanin, i) {
                    result = result && parcours_k2(pNtk,cut, pFanin, computed_interior);
                }
                return result;
            }
        }
    }
    return true;
}
bool check_k2(Abc_Ntk_t * pNtk, KLCut & cut, std::vector<int> & computed_interior){
    bool result = true;
    for (int id : cut.first){
        Abc_Obj_t * pNode = Abc_NtkObj(pNtk, id);
        result = result && parcours_k2(pNtk, cut, pNode, computed_interior);
    }
    return result;
}

bool parcours_k3(Abc_Ntk_t * pNtk, KLCut & cut, Abc_Obj_t * pNode){
    if (Abc_NodeIsTravIdCurrent(pNode)){
        return false;
    }
    else {
        if (Abc_ObjIsPi(pNode)){
            return true;
        }
        else {
            Abc_Obj_t * pFanin;
            int i;
            bool result = false;
            Abc_ObjForEachFanin(pNode, pFanin, i) {
                result = result || parcours_k3(pNtk,cut, pFanin);
            }
            return result;
        }
    }
}
bool check_k3(Abc_Ntk_t * pNtk, KLCut & cut){
    bool result = true;
    for (int id : cut.second){
        Abc_Obj_t * pNode = Abc_NtkObj(pNtk, id);
        if (Abc_NodeIsTravIdCurrent(pNode)){
            Abc_Obj_t * pFanin;
            int i;
            bool mid_res = Abc_ObjIsPi(pNode);
            Abc_ObjForEachFanin(pNode, pFanin, i) {
                mid_res = mid_res || parcours_k3(pNtk,cut, pFanin);
            }
            result = result && mid_res;
        }
        else {
            return false;
        }
    }
    return result;
}

bool check_k4(Abc_Ntk_t * pNtk, std::vector<int> & interior){
    for (int id : interior){
        Abc_Obj_t * pNode = Abc_NtkObj(pNtk, id);
        Abc_Obj_t * pFanout;
        int i;
        Abc_ObjForEachFanout(pNode, pFanout, i) {
            if (Abc_ObjIsPo(pFanout)) {
                return false;
            }
            if (!Abc_NodeIsTravIdCurrent(pFanout)){
                return false;
            }
        }
    }
    return true;
}





void Lsv_PA2_kl_flex(Abc_Ntk_t* pNtk, int k, int l) {
    Vec_Ptr_t * internal_nodes = Abc_NtkDfs(pNtk, 0);
    std::vector<int> internal_id;

    Abc_Obj_t * pNode;
    int i;
    Vec_PtrForEachEntry(Abc_Obj_t *, internal_nodes, pNode, i) {
        internal_id.push_back(Abc_ObjId(pNode));
    }
    Vec_PtrFree(internal_nodes);

    // combine the cuts of up to l different nodes
    std::vector<std::vector<int>> every_l_subset = every_subset_smaller_than_n(internal_id, l);
    
    auto allCuts = enumerateAllKCuts(pNtk, k);


    std::vector<KLCut> candidates;
    for (auto s : every_l_subset){
        KLCut cur;
        cur.first = s;
        every_combination_of_kcuts(allCuts, s, k, 0, cur, candidates);
    }


    // check K2, K3 and K4
    std::vector<KLCut> all_KLcuts;
    std::vector<std::vector<int>> all_KLcuts_interiors;
    for (auto cut : candidates){
        //printKLCut(cut);
        Abc_NtkIncrementTravId(pNtk);
        std::vector<int> interior;
        if (check_k2(pNtk, cut, interior)){
            //printf("  -  OK K2");
            if (check_k3(pNtk, cut)){
                //printf("  -  OK K3");
                if (check_k4(pNtk, interior)){
                    //printf("  -  OK K4");
                    all_KLcuts.push_back(cut);
                    all_KLcuts_interiors.push_back(interior);
                }
            }
        }
        //printf("\n");
    }

    /*for (int i = 0; i<all_KLcuts.size(); i++){
        printKLCut(all_KLcuts[i]); printf("\t\t%d\n", all_KLcuts_interiors[i].size() + all_KLcuts[i].first.size());
    }*/

    // recup taille max
    int max_size = 0;
    for (int i = 0; i<all_KLcuts.size(); i++){
        if (all_KLcuts_interiors[i].size() + all_KLcuts[i].first.size() > max_size){
            max_size = all_KLcuts_interiors[i].size() + all_KLcuts[i].first.size();
        }
    }
    //filtrer les trop petits
    std::vector<KLCut> all_max_KLcuts;
    std::vector<std::vector<int>> all_max_KLcuts_interiors;
    for (int i = 0; i<all_KLcuts.size(); i++){
        if (all_KLcuts_interiors[i].size() + all_KLcuts[i].first.size() == max_size){
            all_max_KLcuts.push_back(all_KLcuts[i]);
            all_max_KLcuts_interiors.push_back(all_KLcuts_interiors[i]);
        }
    }

    /* STEP 2 */
    
    /*for (int i = 0; i<all_max_KLcuts.size(); i++){
        printKLCut(all_max_KLcuts[i]); printf("\t\t%d\n", all_max_KLcuts_interiors[i].size() + all_max_KLcuts[i].first.size());


        // build the miter network
        Abc_Ntk_t * pMiterNetwork = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);

        // create the Pi
        Abc_Obj_t* pPi; int j;
        Abc_NtkForEachPi(pNtk, pPi, j){
            Abc_NtkCreatePi(pMiterNetwork); // miter_Pi_[j] = x_[j]
        }
        for (int n=0; n<all_max_KLcuts[i].first.size(); n++){
            Abc_NtkCreatePi(pMiterNetwork); // miter_Pi_[|X| + j] = p_j
        }

        // create the Po
        Abc_Obj_t* mu = Abc_NtkCreatePo(pMiterNetwork);

        for (int n=0; n<all_max_KLcuts[i].second.size(); n++){
            Abc_NtkCreatePo(pMiterNetwork); // miter_Pi_[1 + j] = u_j
        }

        // create the end of the circuit
        Abc_AigOr;
        Abc_Obj_t *Abc_AigOr(Abc_Aig_t *pMan, Abc_Obj_t *p0, Abc_Obj_t *p1);
    }*/

   /* STEP 2 */
    
}




int Lsv_PA2_Command_kl_flex(Abc_Frame_t* pAbc, int argc, char** argv) {
    Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
    int c;
    int k;
    int l;
    Extra_UtilGetoptReset();
    while ((c = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
        switch (c) {
        case 'h':
            goto usage;
        default:
            goto usage;
        }
    }
    if ( globalUtilOptind == argc ) 
    {
        Abc_Print(-1, "missing arguments k, l\n" );
        goto usage;
    }
    else if (argc == 2) {
        Abc_Print(-1, "missing argument l\n" );
        goto usage;
    }
    else if (argc > 3){
        Abc_Print(-1, "too many arguments\n" );
        goto usage;
    }
    
    k = atoi( argv[globalUtilOptind]);
    l = atoi( argv[globalUtilOptind + 1]);

    // vérif 2 ≤ k ≤ 6 and 1 ≤ l ≤ 4

    if (!pNtk) {
        Abc_Print(-1, "Empty network.\n");
        return 1;
    }
    
    Lsv_PA2_kl_flex(pNtk, k, l);
    
    return 0;


    usage:
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l> [-h]\n");
    Abc_Print(-2, "\t        enumerate all KL cuts (U, V) of the current network with |U| ≤ k and |V| ≤ l, determine the maximum size among them, and print one line for each maximum KL cut\n");
    Abc_Print(-2, "\t-h    : print the command usage\n");
    return 1;
}