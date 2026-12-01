#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver.h"
#include <bits/stdc++.h>
using namespace std;

extern "C" {
  Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandLsv(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandLsv, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandLsv, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void destroy(Abc_Frame_t* pAbc) {}

struct Cut{
    int ids[6];
    int size;
};

// Keep the nodes in a cut in ascending order when taking union
int unionCut(const Cut& a, const Cut& b, int k, Cut& out) {
  int i = 0, j = 0;
  out.size = 0;
  while (i < a.size || j < b.size) {
    int x;
    if (i == a.size) {
      x = b.ids[j++];
    }
    else if (j == b.size) {
      x = a.ids[i++];
    }
    else if (a.ids[i] < b.ids[j]) {
      x = a.ids[i++];
    }
    else if (a.ids[i] > b.ids[j]) {
      x = b.ids[j++];
    }
    else {
      x = a.ids[i]; i++; j++;
    }
    if (out.size >= k)
      return k + 1;
    out.ids[out.size++] = x;
  }
  return out.size;
}

// Notice that the answer in the example is ascending, this is for sort
bool cutLess(const Cut& a, const Cut& b) {
  if (a.size != b.size)
    return a.size < b.size;
  for (int i = 0; i < a.size; ++i) {
    if (a.ids[i] != b.ids[i])
      return a.ids[i] > b.ids[i];
  }
  return false;
}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct CutEnumerator{
    int k;
    int minimal;
    vector<vector<Cut>> cache; //We memorized all cuts that have already been calculated
    vector<unsigned char> ready;
};

void cutInit(CutEnumerator* state, Abc_Ntk_t* ntk, int k) {
    int n = Abc_NtkObjNumMax(ntk);
    state->k = k;
    state->minimal = 0; //Add this one to improve efficiency
    state->cache.resize(n);
    state->ready.assign(n, 0);
}

const vector<Cut>* cutGet(CutEnumerator* state, Abc_Obj_t* obj) {
  int id = Abc_ObjId(obj);
  if (state->ready[id] == 1)
    return &state->cache[id]; //If we already calculate this object, than return it directly
  state->ready[id] = 1;
  vector<Cut>* result = &state->cache[id];
  if (obj->Type == ABC_OBJ_CONST1) { //This is a always true node 
    Cut empty = {};
    result->push_back(empty);
  }else if (!Abc_AigNodeIsAnd(obj)) { //THis is a leaf node
    Cut c = {};
    c.ids[0] = id;
    c.size = 1;
    result->push_back(c);
  }else{
    Cut c = {};
    c.ids[0] = id;
    c.size = 1;
    result->push_back(c);
        
    const vector<Cut>* left = cutGet(state, Abc_ObjFanin0(obj)); //Left child
    const vector<Cut>* right = cutGet(state, Abc_ObjFanin1(obj)); //Right child
    int l = left->size(); int r = right->size();
    for (size_t i = 0; i < l; i++) {
      for (size_t j = 0; j < r; j++) {
        Cut combined = {};
        int union_size=unionCut((*left)[i], (*right)[j], state->k, combined);
        if(union_size<=state->k)
          result->push_back(combined);
      }
    }
  }
  sort(result->begin(), result->end(), cutLess);
  vector<Cut> kept; 
  //For PA2's sake, ask my AI to fix this part's efficiency 
  for (size_t i = 0; i < result->size(); i++) {
    const Cut& c = (*result)[i];
    if(!kept.empty() && !cutLess(kept.back(), c))
      continue;
    int dominated = 0;
    if (state->minimal){
      for (size_t j=0; j<kept.size(); j++){
        const Cut& d= kept[j];
        int a=0, b=0;
        while (a<d.size&&b<c.size){
          if (d.ids[a]==c.ids[b]){a++; b++;}
          else if (d.ids[a]>c.ids[b]){b++;}
          else{break;}
        }
        if (a==d.size){dominated = 1; break;}
      }
    }
    if (!dominated){kept.push_back(c);}
  }
  result->swap(kept);
  return result;
}

int truthCalculate(Abc_Ntk_t* ntk, Abc_Obj_t* root, const Cut* cut, uint64_t* output) {
  int n = Abc_NtkObjNumMax(ntk);
  int count = 1 << cut->size; //count from 000000 to 111111
  int table[64] = {}; //There are at most 64 bits
  vector<int> leafPos(n, -1);
  vector<int> value(n, 0);
  vector<int> done(n, 0);
  for (int i = 0; i < cut->size; i++)
    leafPos[cut->ids[i]] = i;
  for (int j = 0; j < count; j++) {
    fill(done.begin(), done.end(), 0);
    vector<Abc_Obj_t*> st;
    st.push_back(root);
    while (!st.empty()) {
      Abc_Obj_t* obj = st.back();
      int id = Abc_ObjId(obj);
      if (done[id]) {
        st.pop_back();
        continue;
      }
      if (leafPos[id] != -1) {
        int p = leafPos[id];
        value[id] = (j >> (cut->size - 1 - p)) & 1;
        done[id] = 1;
        st.pop_back();
        continue;
      }
      if (obj->Type == ABC_OBJ_CONST1) {
        value[id] = 1;
        done[id] = 1;
        st.pop_back();
        continue;
      }
      //Non-leaf node error handling
      if (!Abc_AigNodeIsAnd(obj))
        return 0;
      Abc_Obj_t* left = Abc_ObjFanin0(obj);
      Abc_Obj_t* right = Abc_ObjFanin1(obj);
      int l = Abc_ObjId(left);
      int r = Abc_ObjId(right);
      if (!done[l]) {
        st.push_back(left);
        continue;
      }
      if (!done[r]) {
        st.push_back(right);
        continue;
      }
      int a = value[l];
      int b = value[r];
      if (Abc_ObjFaninC0(obj))
        a = !a;
      if (Abc_ObjFaninC1(obj))
        b = !b;
      value[id] = a & b;
      done[id] = 1;
      st.pop_back();
      }
      table[j] = value[Abc_ObjId(root)];
  }
  uint64_t ans = 0;
  for (int i=count-1; i>=0; i--) {
    ans*=2;
    ans+= table[i];
  }
  *output = ans;
  return 1;
}

//This one is easier since we have CUDD stuff 
DdNode* buildBdd(DdManager* manager, uint64_t truth, int offset, int length, int level){
  uint64_t bits = truth >> offset;
  uint64_t mask = (length == 64) ? UINT64_MAX : ((uint64_t(1) << length) - 1);
  if ((bits & mask) == 0) {
    DdNode* zero = Cudd_ReadLogicZero(manager);
    Cudd_Ref(zero);
    return zero;
  }
  if ((bits & mask) == mask) {
    DdNode* one = Cudd_ReadOne(manager);
    Cudd_Ref(one);
    return one;
  }
  int half = length / 2;
  DdNode* low = buildBdd(manager, truth, offset, half, level + 1);
  if (low == NULL)
    return NULL;
  DdNode* high = buildBdd(manager, truth, offset + half, half, level + 1);
  if (high == NULL) {
    Cudd_RecursiveDeref(manager, low);
    return NULL;
  }
  DdNode* node = Cudd_bddIte(manager, Cudd_bddIthVar(manager, level),high, low);
  if (node != NULL)
    Cudd_Ref(node);
  Cudd_RecursiveDeref(manager, low);
  Cudd_RecursiveDeref(manager, high);
  return node;
}

void printCut(int root, const Cut& cut){
  printf("%d: ", root);
  for (int j = 0; j < cut.size; j++) {
    if (j > 0)
      printf(" ");
    printf("%d", cut.ids[j]);
  }
  printf(": ");
}

int Lsv_CommandLsv(Abc_Frame_t* pAbc, int argc, char** argv) {
  //Fix naming issue in PA1
  if (argc != 2) {
    Abc_Print(-2, "usage: %s <k>\n", argv[0]);
    return 1;
  }
  int bddMode = strcmp(argv[0], "lsv_cut_bddsize") == 0;
  char* end;
  long k = strtol(argv[1], &end, 10);
  if (end == argv[1] || *end != '\0' || k < 2 || k > 6) {
    Abc_Print(-2, "k must be an integer in [2, 6].\n");
    return 1;
  }
  Abc_Ntk_t* ntk = Abc_FrameReadNtk(pAbc);
  if (ntk == NULL) {
    Abc_Print(-1, "Empty network. Read a BLIF first.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(ntk)) {
    Abc_Print(-1, "An AIG is required. Run 'strash' first.\n");
    return 1;
  }
  DdManager* manager = NULL;
  if (bddMode) {
    manager = Cudd_Init((int)k, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);
    if (manager == NULL) {
      Abc_Print(-1, "Unable to initialize CUDD.\n");
      return 1;
    }
    Cudd_AutodynDisable(manager);
  }
  CutEnumerator cuts;
  cutInit(&cuts, ntk, (int)k);
  cuts.minimal = 1;
  int status = 0;
  Abc_Obj_t* node;
  int index;
  Abc_AigForEachAnd(ntk, node, index) {
    const vector<Cut>* nodeCuts = cutGet(&cuts, node);
    for (size_t i = 0; i < nodeCuts->size(); i++) {
      const Cut* cut = &(*nodeCuts)[i];
      uint64_t truth = 0;
      if (!truthCalculate(ntk, node, cut, &truth)) {
        Abc_Print(-1, "Invalid cut at AIG node %d.\n", Abc_ObjId(node));
        status = 1;
        break;
      }
      int size = 0;
      if (bddMode) {
        DdNode* bdd = buildBdd(manager, truth, 0, 1 << cut->size, 0);
        if (bdd == NULL) {
          Abc_Print(-1, "BDD creation failed at node %d.\n", Abc_ObjId(node));
          status = 1;
          break;
        }
        size = Cudd_DagSize(bdd);
        Cudd_RecursiveDeref(manager, bdd);
      }
      printCut(Abc_ObjId(node), *cut);
      if (bddMode)
        printf("%d\n", size);
      else
        printf("%llX\n", (unsigned long long)truth);
    }
    if (status)
      break;
  }
  if (manager != NULL)
    Cudd_Quit(manager);
  return status;
}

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

struct KLCut {
  Cut roots;
  Cut leaves;
};

int klDFS(Abc_Ntk_t* ntk, const Cut& roots, const Cut& leaves, vector<int>& seen){
  fill(seen.begin(), seen.end(), 0);
  vector<int> st;
  for (int i=0; i<roots.size; i++)
    st.push_back(roots.ids[i]);
  while (!st.empty()) {
    int id = st.back();
    st.pop_back();
    if (seen[id])
      continue;
    int count=0;
    for (int i = 0; i < leaves.size; i++){
      if (leaves.ids[i] == id)
        break;
      count++;
    }
    if (count<leaves.size)
      continue;
    Abc_Obj_t* obj=Abc_NtkObj(ntk, id);
    if (obj->Type==ABC_OBJ_CONST1)
      continue;
    if (!Abc_AigNodeIsAnd(obj))
      return 0;
    seen[id] = 1;
    st.push_back(Abc_ObjId(Abc_ObjFanin0(obj)));
    st.push_back(Abc_ObjId(Abc_ObjFanin1(obj)));
  }
  return 1;
}

int klCutSize(Abc_Ntk_t* ntk, const Cut& roots, const Cut& leaves){
  for (int i=0; i<roots.size; i++) {
    for (int j=0; j<leaves.size; j++) {
      if (roots.ids[i] == leaves.ids[j])
        return -1;
    }
  }
  int n=Abc_NtkObjNumMax(ntk);
  vector<int> seen(n, 0);
  if (!klDFS(ntk, roots, leaves, seen))
    return -1;
  int size=0;
  for (int id=0; id<n; id++){
    if (!seen[id])
      continue;
    size++;
    int c=0;
    for (int j=0; j<roots.size; j++) {
      if (roots.ids[j] == id)
        break;
      c++;
    }
    if (c<roots.size)
      continue;
    Abc_Obj_t* obj = Abc_NtkObj(ntk, id);
    Abc_Obj_t* fo;
    Abc_ObjForEachFanout(obj, fo, c) {
      if (!seen[Abc_ObjId(fo)])
        return -1;
    }
  }
  for (int i=0; i<leaves.size; i++) {
    Cut fewer=leaves;
    for (int j=i+1; j<fewer.size; j++)
      fewer.ids[j-1]=fewer.ids[j];
    fewer.size--;
    if (klDFS(ntk, roots, fewer, seen))
      return -1;
  }
  return size;
}

void findKLCuts(Abc_Ntk_t* ntk, CutEnumerator* dp, const vector<int>& aIds, int start, int l, Cut roots, const vector<Cut>& candidates, int* bestSize, vector<KLCut>& best) {
  if (roots.size > 0) {
    for (size_t i=0; i < candidates.size(); i++) {
      int s=klCutSize(ntk, roots, candidates[i]);
      if (s<0|| s<*bestSize)
        continue;
      if (s>*bestSize) {
        *bestSize = s;
        best.clear();
      }
      KLCut cut;
      cut.roots = roots;
      cut.leaves = candidates[i];
      best.push_back(cut);
    }
  }
  if (roots.size == l)
    return;
  for (int i=start; i<(int)aIds.size(); i++) {
    Cut newRoots=roots;
    newRoots.ids[newRoots.size++]=aIds[i];
    const vector<Cut>* single = cutGet(dp, Abc_NtkObj(ntk, aIds[i]));
    vector<Cut> next;
    for (size_t j=0; j<candidates.size(); j++) {
      int cand_count=0;
      for (int j1=0; j1<candidates[j].size; j1++) {
        if (candidates[j].ids[j1]==aIds[i])
          break;
        cand_count++; 
      }
      if (cand_count<candidates[j].size)
        continue;
      for (size_t j1=0; j1<single->size(); j1++) {
        Cut u={};
        if (unionCut(candidates[j], (*single)[j1], dp->k, u) > dp->k)
          continue;
        int flag = 1;
        for (int p=0; p<newRoots.size && flag; p++) {
          for (int q=0; q<u.size; q++){
            if (u.ids[q] == newRoots.ids[p]){
              flag = 0;
              break;
            }
          }
        }
        if (flag)
          next.push_back(u);
      }
    }
    sort(next.begin(), next.end(), cutLess);
    size_t count=0;
    for (size_t j=0; j<next.size(); j++) {
      if (count==0 || cutLess(next[count-1], next[j]))
        next[count++]=next[j];
    }
    next.resize(count);
    if (!next.empty())
      findKLCuts(ntk, dp, aIds, i+1, l, newRoots, next, bestSize, best);
  }
}

int computeFlexibility(Abc_Ntk_t* ntk, const KLCut& cut, unsigned* masks){

  Abc_Ntk_t* mit=Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  if (mit == NULL)
    return 0;
  Abc_Aig_t* man= (Abc_Aig_t*)mit->pManFunc;
  int count = Abc_NtkObjNumMax(ntk);
  vector<Abc_Obj_t*> normal(count, NULL), forced(count, NULL);
  int id = Abc_ObjId(Abc_AigConst1(ntk));
  normal[id] = forced[id] = Abc_AigConst1(mit);
  Abc_Obj_t* obj;

  int level;
  Abc_NtkForEachPi(ntk, obj, level) {
    id = Abc_ObjId(obj);
    normal[id] = forced[id] = Abc_NtkCreatePi(mit);
  }

  int c=0;
  for (int i=0; i<cut.roots.size; i++){
    c++;
    forced[cut.roots.ids[i]] = Abc_NtkCreatePi(mit);
  }
  Vec_Ptr_t* nodes = Abc_NtkDfs(ntk, 1);
  Vec_PtrForEachEntry(Abc_Obj_t*, nodes, obj, c) {
    if (!Abc_AigNodeIsAnd(obj))
      continue;
    id = Abc_ObjId(obj);
    int a = Abc_ObjId(Abc_ObjFanin0(obj));
    int b = Abc_ObjId(Abc_ObjFanin1(obj));
    int ca = Abc_ObjFaninC0(obj);
    int cb = Abc_ObjFaninC1(obj);
    normal[id] = Abc_AigAnd(man, Abc_ObjNotCond(normal[a], ca),Abc_ObjNotCond(normal[b], cb));
    if (forced[id] == NULL)
      forced[id] = Abc_AigAnd(man, Abc_ObjNotCond(forced[a], ca),Abc_ObjNotCond(forced[b], cb));
  }
  Vec_PtrFree(nodes);
  Abc_Obj_t* mu = Abc_ObjNot(Abc_AigConst1(mit));
  Abc_NtkForEachPo(ntk, obj, c) {
    id = Abc_ObjId(Abc_ObjFanin0(obj));
    mu = Abc_AigOr(man, mu, Abc_AigXor(man, normal[id], forced[id]));
  }
  for (int i=0; i<cut.leaves.size; i++)
    Abc_ObjAddFanin(Abc_NtkCreatePo(mit), normal[cut.leaves.ids[i]]);
  Abc_ObjAddFanin(Abc_NtkCreatePo(mit), mu);

  Aig_Man_t* dar = Abc_NtkToDar(mit, 0, 0);
  Cnf_Dat_t* cnf = dar ? Cnf_Derive(dar, cut.leaves.size+1) : NULL;
  sat_solver* sat = cnf ? (sat_solver*)Cnf_DataWriteIntoSolver(cnf, 1, 0) : NULL;
  
  int ok = (sat!=NULL);
  if (ok){
    int uVar[6], pVar[4];
    int muVar = cnf->pVarNums[Aig_ManCo(dar, cut.leaves.size)->Id];
    ok = muVar >= 0;
    for (int j=0; j<cut.leaves.size; j++) {
      uVar[j] = cnf->pVarNums[Aig_ManCo(dar, j)->Id];
      if (uVar[j]<0){ok=0;}
    }
    for (int j=0; j<cut.roots.size; j++) {
      pVar[j] = cnf->pVarNums[Aig_ManCi(dar, Abc_NtkPiNum(ntk)+j)->Id];
      if (pVar[j]<0){ok=0;}
    }

    if (ok) {
      lit a[11];
      a[cut.leaves.size+cut.roots.size] = Abc_Var2Lit(muVar, 0);
      int twopowl = 1<<cut.leaves.size;
      int twopowr = 1<<cut.roots.size;
      for (int u=0; u<twopowl && ok; u++) {
        masks[u] = 0;
        for (int j=0; j<cut.leaves.size; j++) {
          int bit = (u>>(cut.leaves.size-1-j))&1;
          a[j] = Abc_Var2Lit(uVar[j], 1-bit);
        }
        for (int d=0; d<twopowr; d++) {
          for (int j=0; j<cut.roots.size; j++) {
            int bit = (d>>(cut.roots.size-1-j)) & 1;
            a[cut.leaves.size+j] = Abc_Var2Lit(pVar[j], 1-bit);
          }
          int res = sat_solver_solve(sat,a,a+cut.leaves.size+cut.roots.size+1, 0, 0, 0, 0);
          if (res == l_Undef){
            ok = 0; break;
          }
          if (res == l_False)
            masks[u] |= 1u<<d;
        }
      }
    }
  }
  if (sat) sat_solver_delete(sat);
  if (cnf) Cnf_DataFree(cnf);
  if (dar) Aig_ManStop(dar);
  Abc_NtkDelete(mit);
  return ok;

}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {

  if (argc != 3)
    return 1;
  int k = atoi(argv[1]);
  int l = atoi(argv[2]);
  Abc_Ntk_t* ntk = Abc_FrameReadNtk(pAbc);
  CutEnumerator dp;
  cutInit(&dp, ntk, k);
  dp.minimal = 1;

  vector<int> aIds;
  Abc_Obj_t* obj;
  int level;
  Abc_NtkForEachNode(ntk, obj, level) {
    if (Abc_AigNodeIsAnd(obj))
      aIds.push_back(Abc_ObjId(obj));
  }
  sort(aIds.begin(), aIds.end());
  Cut empty = {};
  vector<Cut> candidates(1, empty);
  vector<KLCut> best;
  int bestSize=-1;

  findKLCuts(ntk, &dp, aIds, 0, l, empty, candidates, &bestSize, best);
  for (size_t j=0; j<best.size(); j++) {
    KLCut* cut = &best[j];
    unsigned masks[64];
    if (!computeFlexibility(ntk, *cut, masks)){return 1;}
    for (int i = 0; i<cut->roots.size; i++){
      if (i){printf(" ");}
      printf("%d", cut->roots.ids[i]);
    }
    printf(":");
    int totalsize = 1<<cut->leaves.size;
    for (int i=0; i<cut->leaves.size; i++)
      printf(" %d", cut->leaves.ids[i]);
    printf(":");
    for (int i=0; i<totalsize; i++)
      printf(" %X", masks[i]);
    printf("\n");
  }
  return 0;
}