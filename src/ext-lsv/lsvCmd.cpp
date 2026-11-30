#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "bdd/cudd/cudd.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver.h"
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <utility>
#include <array>
#include <unordered_set>

extern "C" {
Aig_Man_t* Abc_NtkToDar(Abc_Ntk_t* pNtk, int fExors, int fRegisters);
}

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTT(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandDumpAig(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);


void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTT, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBddSize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_dump_aig", Lsv_CommandDumpAig, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void destroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer = { init, destroy };

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer); }
} lsvPackageRegistrationManager;

///////////////////////////////
////////// Start PA1 //////////
////////// Start 4.1 //////////
///////////////////////////////

// make command:
// make ABC_USE_STDINT_H=1 -j$(nproc)

// A k-feasible cut is represented as a sorted (ascending by node ID) list of
// leaf node IDs. Sorting is required both for cheap dominance/duplicate
// checks (two-pointer) and for deterministic truth-table bit.
// Ordering (smallest ID = MSB, see Lsv_ComputeCutTruthTable).
struct Lsv_Cut_t {
  std::vector<int> leaves; // list of node IDs
};


// Merge two sorted, duplicate-free leaf lists (cuts of the two fan-ins) into
// a single sorted, duplicate-free leaf list. Returns false (and leaves
// outMerged's contents unspecified/partial) as soon as the merged size would
// exceed k.
//
// Standard sorted-merge with dedup: at each step we compare the fronts of
// both lists, take the smaller one (or either, if equal, and advance both
// pointers to skip the duplicate), and append it to the result.
static bool Lsv_MergeCuts(const std::vector<int>& leavesA,
  const std::vector<int>& leavesB, int k,
  std::vector<int>& outMerged) {
  outMerged.clear(); // out put vector, it is cleared at the start
  outMerged.reserve(leavesA.size() + leavesB.size());

  size_t i = 0, j = 0;
  while (i < leavesA.size() || j < leavesB.size()) {
    int nextVal;
    if (i >= leavesA.size()) { // A is exhausted, take from B.
      nextVal = leavesB[j++];
    }
    else if (j >= leavesB.size()) { // B is exhausted, take from A.
      nextVal = leavesA[i++];
    }
    else if (leavesA[i] < leavesB[j]) { // A's front is smaller, take it.
      nextVal = leavesA[i++];
    }
    else if (leavesB[j] < leavesA[i]) { // B's front is smaller, take it.
      nextVal = leavesB[j++];
    }
    else {
      // Equal: same leaf appears in both cuts, only keep one copy.
      nextVal = leavesA[i];
      ++i;
      ++j;
    }

    if (static_cast<int>(outMerged.size()) >= k) { // exceeded k-feasibility limit
      return false;
    }
    outMerged.push_back(nextVal); // no violation, append to result and continue
  }
  return true;
}


// Returns true if `smaller` is a subset of `bigger`. Both must be sorted
// ascending. Classic two-pointer subset test: walk both lists together;
// every element of `smaller` must be found in `bigger` along the way.
static bool Lsv_IsCutSubset(const std::vector<int>& smaller,
  const std::vector<int>& bigger) {
  if (smaller.size() > bigger.size())
    return false;

  size_t i = 0, j = 0;
  while (i < smaller.size() && j < bigger.size()) {
    if (smaller[i] == bigger[j]) {
      ++i;
      ++j;
    }
    else if (bigger[j] < smaller[i]) {
      ++j;
    }
    else {
      // bigger[j] > smaller[i]: smaller[i] can never be matched now.
      return false;
    }
  }
  // Success only if we matched every element of `smaller`.
  return i == smaller.size();
}


// Attempt to add a newly-formed cut (given by its sorted leaf list) into
// cutList, applying dedup + dominance filtering
// pseudocode:
//   - If any existing cut is a subset of (or equal to) newLeaves, newLeaves
//     is dominated/duplicate -> discard it entirely.
//   - Otherwise, remove any existing cut that newLeaves dominates (i.e.
//     newLeaves is a subset of it), then append newLeaves.
// Appending at the end (rather than inserting in sorted position) preserves
// the generation order required by the assignment; the TA has confirmed
// cut order doesn't affect grading, but we keep this for
// consistency with the worked example.
static void Lsv_TryAddCut(std::vector<Lsv_Cut_t>& cutList,
  const std::vector<int>& newLeaves) {
  for (const Lsv_Cut_t& existingCut : cutList) {
    if (Lsv_IsCutSubset(existingCut.leaves, newLeaves)) {
      // newLeaves is dominated by (or identical to) an existing cut.
      return;
    }
  }

  // Remove existing cuts that newLeaves dominates.
  cutList.erase(
    std::remove_if(cutList.begin(), cutList.end(),
      [&newLeaves](const Lsv_Cut_t& existingCut) {
        return Lsv_IsCutSubset(newLeaves, existingCut.leaves);
      }),
    cutList.end());

  Lsv_Cut_t newCut;
  newCut.leaves = newLeaves;
  cutList.push_back(std::move(newCut));
}


// Enumerate all k-feasible cuts for every node in the AIG.
//
// outCuts is indexed by Abc_ObjId(node); outCuts[id] = Phi(node), the list
// of k-feasible cuts rooted at that node. Caller is responsible for sizing
// nothing in advance -- this function resizes outCuts itself based on
// Abc_NtkObjNumMax(pNtk).
//
// Per the assignment's pseudocode:
//   - Every CI (primary input) gets only its trivial cut {itself}.
//   - Every internal AND node gets: its trivial cut {itself}, plus every
//     valid (size <= k, non-dominated) merge of a cut from fanin0's Phi
//     with a cut from fanin1's Phi.
//   - AND nodes are processed in increasing node-ID order, which for a
//     structurally-hashed (strashed) AIG is guaranteed to be a topological
//     order (a node's ID is always greater than both its fanins' IDs), so
//     Abc_AigForEachAnd's natural iteration order is safe to use directly.
static void Lsv_EnumerateKFeasibleCuts(Abc_Ntk_t* pNtk, int k,
  std::vector<std::vector<Lsv_Cut_t>>& outCuts) {
  // Resize outCuts, vector<Lsv_Cut_t> is 2D vector
  outCuts.assign(Abc_NtkObjNumMax(pNtk) + 1, std::vector<Lsv_Cut_t>());

  // Step 1: every primary input gets only the trivial cut.
  Abc_Obj_t* pCiObj;
  int ciIndex;
  Abc_NtkForEachCi(pNtk, pCiObj, ciIndex) {
    int id = Abc_ObjId(pCiObj);
    Lsv_Cut_t trivialCut;
    trivialCut.leaves.push_back(id);
    outCuts[id].push_back(std::move(trivialCut));
  }

  // Step 2: process internal AND nodes in topological (increasing ID) order.
  Abc_Obj_t* pNode;
  int nodeIndex;
  Abc_AigForEachAnd(pNtk, pNode, nodeIndex) {
    int id = Abc_ObjId(pNode);

    // Trivial cut {node itself} always comes first.
    Lsv_Cut_t trivialCut;
    trivialCut.leaves.push_back(id);
    outCuts[id].push_back(std::move(trivialCut));

    Abc_Obj_t* pFanin0 = Abc_ObjFanin0(pNode);
    Abc_Obj_t* pFanin1 = Abc_ObjFanin1(pNode);
    const std::vector<Lsv_Cut_t>& fanin0Cuts = outCuts[Abc_ObjId(pFanin0)];
    const std::vector<Lsv_Cut_t>& fanin1Cuts = outCuts[Abc_ObjId(pFanin1)];

    // Outer loop over fanin0's cuts, inner loop over fanin1's cuts, matching
    // the order specified in the assignment's pseudocode.
    std::vector<int> mergedLeaves;
    for (const Lsv_Cut_t& cutA : fanin0Cuts) {
      for (const Lsv_Cut_t& cutB : fanin1Cuts) {
        if (!Lsv_MergeCuts(cutA.leaves, cutB.leaves, k, mergedLeaves)) {
          // Merged cut would exceed k leaves -- discard.
          continue;
        }
        Lsv_TryAddCut(outCuts[id], mergedLeaves);
      }
    }
  }
}


// Evaluate the AIG cone rooted at pObj for ONE particular INPUT ASSIGNMENT
// (eg: 00101101), given a mapping from leaf node ID -> bit position within
// the cut. Uses a stamp-based memo so that shared sub-cones are only evaluated
// once per assignment, without needing to clear the whole array per assignment.
//
// Correctly handles inverted fanin edges (Abc_ObjFaninC0/1) and the
// constant-1 node.
static int Lsv_EvalCutAtAssignment(
  Abc_Obj_t* pObj, const std::unordered_map<int, int>& leafBitPos,
  int assignment, int numLeaves, std::vector<int>& stampArr,
  std::vector<int>& valArr, int stampCounter) {
  int id = Abc_ObjId(pObj);

  // Base case 1: pObj is one of the cut's leaves. Its value comes directly
  // from the input assignment bits, not from recursing further.
  auto leafIt = leafBitPos.find(id);
  if (leafIt != leafBitPos.end()) {
    // Leaf at sorted position p (p = 0 -> smallest node ID) corresponds to
    // bit weight (numLeaves - 1 - p): smallest ID = MSB of the index.
    int bitWeight = numLeaves - 1 - leafIt->second;
    return (assignment >> bitWeight) & 1;
  }

  // Base case 2: constant-1 node (not expected in this assignment's test
  // circuits, but handled defensively).
  if (Abc_AigNodeIsConst(pObj)) {
    return 1;
  }

  // Memoized case: pObj already evaluated for this assignment.
  if (stampArr[id] == stampCounter) {
    return valArr[id];
  }

  // Recursive case: pObj is an internal AND node inside the cut's cone but
  // not itself a leaf. Evaluate both fanins (respecting inverted edges)
  // and AND them together.
  int fanin0Val = Lsv_EvalCutAtAssignment(Abc_ObjFanin0(pObj), leafBitPos,
    assignment, numLeaves, stampArr,
    valArr, stampCounter) ^
    Abc_ObjFaninC0(pObj);   // XOR with the inversion flag
  int fanin1Val = Lsv_EvalCutAtAssignment(Abc_ObjFanin1(pObj), leafBitPos,
    assignment, numLeaves, stampArr,
    valArr, stampCounter) ^
    Abc_ObjFaninC1(pObj);   // XOR with the inversion flag
  int result = fanin0Val & fanin1Val; // AND the two fanin values

  stampArr[id] = stampCounter;
  valArr[id] = result;
  return result;
}


// Compute the truth table of a single cut rooted at pRoot, with the given
// leaves (must be sorted ascending). Evaluates ALL 2^|leaves| input
// ASSIGNMENTS in binary counting order; assignment 0 (00...0) maps to bit 0
// (LSB) of the result, assignment (2^|leaves| - 1) (11...1) maps to the
// highest bit used.
//
// |leaves| is expected to be in [1, 6] for this assignment's test cases
// (k in [2,6]; a trivial cut has exactly 1 leaf), so the result always fits
// comfortably in a uint64_t.
static uint64_t Lsv_ComputeCutTruthTable(Abc_Ntk_t* pNtk, Abc_Obj_t* pRoot,
  const std::vector<int>& leaves) {
  int numLeaves = static_cast<int>(leaves.size());

  // Map each leaf's node ID to its position within the sorted leaf list.
  std::unordered_map<int, int> leafBitPos;
  for (int pos = 0; pos < numLeaves; ++pos) {
    leafBitPos[leaves[pos]] = pos;
  }

  // Stamp-based memo, sized for any valid node ID in this network. A
  // monotonically increasing stamp per assignment lets us treat the memo as
  // "cleared" in O(1) rather than re-zeroing the whole array for every one
  // of the (up to 64) assignments.
  std::vector<int> stampArr(Abc_NtkObjNumMax(pNtk) + 1, 0);
  std::vector<int> valArr(Abc_NtkObjNumMax(pNtk) + 1, 0);
  int stampCounter = 0;

  uint64_t truthTable = 0;
  int numAssignments = 1 << numLeaves;

  // Enumerate all 2^|leaves| input assignments in binary counting order
  for (int assignment = 0; assignment < numAssignments; ++assignment) {
    ++stampCounter;
    int bitValue = Lsv_EvalCutAtAssignment(pRoot, leafBitPos, assignment,
      numLeaves, stampArr, valArr,
      stampCounter);
    if (bitValue) {
      truthTable |= (static_cast<uint64_t>(1) << assignment);
    }
  }
  return truthTable;
}


// Top-level driver for the "lsv_cut_tt" command: enumerate all k-feasible
// cuts of every internal AND node in the AIG, compute each cut's truth
// table, and print the results in the format required by the assignment.
//
// Per the assignment spec, cuts rooted at primary inputs/outputs are not
// printed (only cuts rooted at internal AND nodes), and node IDs within a
// cut are printed in ascending order (which Lsv_Cut_t::leaves already
// maintains).
static void Lsv_PrintCutTruthTables(Abc_Ntk_t* pNtk, int k) {
  std::vector<std::vector<Lsv_Cut_t>> allCuts;
  // Enumerate all k-feasible cuts for every node in the AIG, storing them
  Lsv_EnumerateKFeasibleCuts(pNtk, k, allCuts);

  // Print in increasing node-ID order (i.e. the same order
  // Abc_AigForEachAnd walks the network), and within each node, in the
  // order cuts were generated (trivial cut first, per Lsv_TryAddCut's
  // append-only behavior). The TA has confirmed cut order does not affect
  // grading, but this keeps output consistent with the assignment's
  // worked example.
  Abc_Obj_t* pNode;
  int nodeIndex;
  Abc_AigForEachAnd(pNtk, pNode, nodeIndex) {
    int id = Abc_ObjId(pNode);
    for (const Lsv_Cut_t& cut : allCuts[id]) {
      uint64_t truthTable = Lsv_ComputeCutTruthTable(pNtk, pNode, cut.leaves);

      printf("%d: ", id);
      for (size_t leafIdx = 0; leafIdx < cut.leaves.size(); ++leafIdx) {
        if (leafIdx > 0)
          printf(" ");
        printf("%d", cut.leaves[leafIdx]);
      }
      // Hexadecimal, uppercase, no leading zeros -- matches assignment's
      // example output (e.g. "2A", "8", "30").
      printf(": %llX\n", static_cast<unsigned long long>(truthTable));
    }
  }
}

// Parse command line
int Lsv_CommandCutTT(Abc_Frame_t* pAbc, int argc, char** argv) {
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Expecting an AIG (run \"strash\" first).\n");
    return 1;
  }
  // Expect exactly one positional argument: <k>.
  if (argc != globalUtilOptind + 1) {
    goto usage;
  }

  {
    int k = atoi(argv[globalUtilOptind]);
    if (k < 1) {
      Abc_Print(-1, "Invalid k = %d: k must be >= 1.\n", k);
      return 1;
    }
    if (k > 6) {
      Abc_Print(0, "Warning: k = %d exceeds the expected range (2-6); proceeding anyway.\n", k);
    }
    Lsv_PrintCutTruthTables(pNtk, k);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_cut_tt [-h] <k>\n");
  Abc_Print(-2, "\t        enumerate k-feasible cuts and print their truth tables\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

///////////////////////////////
//////////  End  4.1 //////////
////////// Start 4.2 //////////
///////////////////////////////


// Recursively build the BDD with a Bottom-Up approach, starting from the leaves.
// The leaves are BDD with only ONE variable (base case). 
// The internal nodes are built by ANDing the BDDs of the fan-ins, and applying complement for inverted edges.
// ANDing is done using Cudd_bddAnd, BDD decision order is determined by the node ID.
//
// memo caches one Cudd_Ref'd DdNode* per node ID already built within this
// cut's cone , so shared sub-cones are only built once. Every stored node is
// Ref'd exactly once at the point it's first computed.
static DdNode* Lsv_BuildCutBdd(
  DdManager* dd, Abc_Obj_t* pObj,
  const std::unordered_map<int, int>& leafVarIndex,
  std::unordered_map<int, DdNode*>& memo) {
  int id = Abc_ObjId(pObj);

  // Already built (covers repeated visits to shared leaves/sub-cones).
  auto memoIt = memo.find(id);
  if (memoIt != memo.end()) {
    return memoIt->second;
  }

  DdNode* result;

  auto leafIt = leafVarIndex.find(id);
  if (leafIt != leafVarIndex.end()) {
    // Base case: pObj is one of the cut's leaves
    result = Cudd_bddIthVar(dd, leafIt->second); // create a BDD variable for this leaf 
    Cudd_Ref(result); 
  }
  else if (Abc_AigNodeIsConst(pObj)) {
    // Base case: constant-1 node (defensive; not expected to occur in this
    // assignment's test circuits, but handled to avoid undefined recursion
    // into a node with no fanin).
    result = Cudd_ReadOne(dd);  // create a BDD for constant 1
    Cudd_Ref(result);
  }
  else {
    // Recursive case: pObj is an internal AND node. Build both fanin' BDDs first, 
    // apply complement for inverted edges, then AND them together.
    DdNode* fanin0Bdd =
      Lsv_BuildCutBdd(dd, Abc_ObjFanin0(pObj), leafVarIndex, memo);
    if (Abc_ObjFaninC0(pObj)) {
      fanin0Bdd = Cudd_Not(fanin0Bdd);
    }

    DdNode* fanin1Bdd =
      Lsv_BuildCutBdd(dd, Abc_ObjFanin1(pObj), leafVarIndex, memo);
    if (Abc_ObjFaninC1(pObj)) {
      fanin1Bdd = Cudd_Not(fanin1Bdd);
    }

    result = Cudd_bddAnd(dd, fanin0Bdd, fanin1Bdd); // AND the two fanin BDDs together
    Cudd_Ref(result); // increment the reference count for the BDD node, so it won't be garbage collected by CUDD
  }

  memo[id] = result;
  return result;
}



// Compute the ROBDD size (Cudd_DagSize) of a single cut rooted at pRoot,
// with the given (sorted ascending) leaves.
//
// A brand-new DdManager is created for this cut alone, sized to exactly
// `leaves.size()` variables. The cost of rebuilding a manager per cut 
// acceptable given k <= 6 keeps cut counts and manager sizes small.
// The manager is destroyed (Cudd_Quit) immediately after reading the size.
static int Lsv_ComputeCutBddSize(Abc_Obj_t* pRoot,
  const std::vector<int>& leaves) {
  int numLeaves = static_cast<int>(leaves.size());

  // Bind each leaf's node ID to a BDD variable index: ascending leaf ID ->
  // ascending variable index -> ascending closeness to the BDD root.
  std::unordered_map<int, int> leafVarIndex;
  for (int pos = 0; pos < numLeaves; ++pos) {
    leafVarIndex[leaves[pos]] = pos;
  }

  // Pre-allocate exactly numLeaves BDD variables (index 0..numLeaves-1),
  // using standard CUDD defaults for the remaining table-sizing parameters.
  DdManager* dd =
    Cudd_Init(numLeaves, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0);

  std::unordered_map<int, DdNode*> memo;
  // Main recursive BDD-building call
  DdNode* rootBdd = Lsv_BuildCutBdd(dd, pRoot, leafVarIndex, memo);

  int bddSize = Cudd_DagSize(rootBdd);

  Cudd_Quit(dd);
  return bddSize;
}


// Top-level driver for the "lsv_cut_bddsize" command: enumerate all
// k-feasible cuts of every internal AND node in the AIG (reusing the exact
// same cut-enumeration logic as lsv_cut_tt), build each cut's ROBDD, and
// print its size in the format required by the assignment.
static void Lsv_PrintCutBddSizes(Abc_Ntk_t* pNtk, int k) {
  std::vector<std::vector<Lsv_Cut_t>> allCuts;
  Lsv_EnumerateKFeasibleCuts(pNtk, k, allCuts);

  Abc_Obj_t* pNode;
  int nodeIndex;
  Abc_AigForEachAnd(pNtk, pNode, nodeIndex) {
    int id = Abc_ObjId(pNode);
    for (const Lsv_Cut_t& cut : allCuts[id]) {
      int bddSize = Lsv_ComputeCutBddSize(pNode, cut.leaves);

      printf("%d: ", id);
      for (size_t leafIdx = 0; leafIdx < cut.leaves.size(); ++leafIdx) {
        if (leafIdx > 0)
          printf(" ");
        printf("%d", cut.leaves[leafIdx]);
      }
      printf(": %d\n", bddSize);
    }
  }
}


// Parse command line for "lsv_cut_bddsize <k>"
int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Expecting an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (argc != globalUtilOptind + 1) {
    goto usage;
  }

  {
    int k = atoi(argv[globalUtilOptind]);
    if (k < 1) {
      Abc_Print(-1, "Invalid k = %d: k must be >= 1.\n", k);
      return 1;
    }
    if (k > 6) {
      Abc_Print(0, "Warning: k = %d exceeds the expected range (2-6); proceeding anyway.\n", k);
    }
    Lsv_PrintCutBddSizes(pNtk, k);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_cut_bddsize [-h] <k>\n");
  Abc_Print(-2, "\t        enumerate k-feasible cuts and print their ROBDD sizes\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

/////////////////////////////
////////// END PA2 //////////
/////////////////////////////

/////////////////////////////
////////// END PA1 //////////
/////////////////////////////


/////////////////////////////
///////// Test Func /////////
/////////////////////////////


// 【輸出格式】
//   PI <id>                             這個 id 是 Primary Input
//   CONST1 <id>                         這個 id 是常數 1 節點（只有真的被用到才印）
//   AND <id> <f0id> <f0c> <f1id> <f1c>  內部 AND 節點：
//         f0id / f1id 是兩個 fanin 的 node id
//         f0c  / f1c  是對應 fanin 是否為反相（1=反相, 0=不反相）
//   PO <id> <fid> <fc>                  Primary Output：fid 是驅動它的 node id，
//                                        fc 是這條邊是否反相
//
// 例如講義 Fig.1 的三節點 AIG（x0=1, x1=2, x2=3；
// node5=AND(x0,~x1)；node6=AND(x1,x2)；node7=AND(node5,~node6)）
// 應該會印出：
//   PI 1
//   PI 2
//   PI 3
//   AND 5 1 0 2 1
//   AND 6 2 0 3 0
//   AND 7 5 0 6 1
//   PO ... ...
void Lsv_NtkDumpAig(Abc_Ntk_t* pNtk) {
  assert(Abc_NtkIsStrash(pNtk));  // 這個指令只在 strash 過的 AIG 上有意義

  Abc_Obj_t* pObj;
  int i;

  // ---- 印出所有 Primary Input ----
  Abc_NtkForEachPi(pNtk, pObj, i) { printf("PI %d\n", Abc_ObjId(pObj)); }

  // ---- 印出常數 1 節點（只有真的有人在用它才印，避免雜訊）----
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNtk);
  if (Abc_ObjFanoutNum(pConst1) > 0) {
    printf("CONST1 %d\n", Abc_ObjId(pConst1));
  }

  // ---- 印出所有內部 AND 節點（每個節點恰好兩個 fanin）----
  Abc_NtkForEachNode(pNtk, pObj, i) {
    if (pObj == pConst1) continue;            // 常數節點已經印過了
    if (Abc_ObjFaninNum(pObj) != 2) continue;  // 防呆：只處理標準的 2-input AND

    printf("AND %d %d %d %d %d\n", Abc_ObjId(pObj), Abc_ObjId(Abc_ObjFanin0(pObj)),
      Abc_ObjFaninC0(pObj), Abc_ObjId(Abc_ObjFanin1(pObj)),
      Abc_ObjFaninC1(pObj));
  }

  // ---- 印出所有 Primary Output ----
  Abc_NtkForEachPo(pNtk, pObj, i) {
    printf("PO %d %d %d\n", Abc_ObjId(pObj), Abc_ObjId(Abc_ObjFanin0(pObj)),
      Abc_ObjFaninC0(pObj));
  }
}

int Lsv_CommandDumpAig(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  if (pNtk == NULL) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1,
      "This command works only on a strashed (AIG) network. "
      "Run \"strash\" first.\n");
    return 1;
  }
  Lsv_NtkDumpAig(pNtk);
  return 0;
}


////////// Example Function //////////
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

///////////////////////////////
////////// Start PA2 //////////
///////////////////////////////

// A KL cut (U, V): roots V and leaves U, both sorted ascending by node ID.
// size = |V| + |interior|.
struct Lsv_KlCut_t {
  std::vector<int> roots;
  std::vector<int> leaves;
  int size;
};

// Scratch data for checking candidate KL cuts. Each "mark" array stores a
// stamp instead of a bool, so it never has to be cleared between candidates:
// a node is marked iff its entry equals the current stamp.
struct Lsv_KlChecker_t {
  Abc_Ntk_t* pNtk;
  int stamp;
  std::vector<int> inU, inV, visited, inInterior, reached;
  std::vector<int> goodStamp; // memo stamp for Lsv_KlReachPi
  std::vector<char> goodVal;  // memo value for Lsv_KlReachPi
  std::vector<int> interior;  // interior node IDs of the last checked cut
  std::vector<Abc_Obj_t*> stack;

  explicit Lsv_KlChecker_t(Abc_Ntk_t* p) : pNtk(p), stamp(0) {
    int n = Abc_NtkObjNumMax(p) + 1;
    inU.assign(n, 0); inV.assign(n, 0); visited.assign(n, 0);
    inInterior.assign(n, 0); reached.assign(n, 0);
    goodStamp.assign(n, 0); goodVal.assign(n, 0);
  }
};

// Does pObj have a path to a PI that touches no leaf? (pObj itself is not a
// leaf.) Results are memoized per cut, because the answer depends only on the
// leaf set, not on which leaf we start from.
static bool Lsv_KlReachPi(Lsv_KlChecker_t& ck, Abc_Obj_t* pObj) {
  int id = Abc_ObjId(pObj);
  if (ck.inU[id] == ck.stamp) return false;   // blocked by a leaf
  if (Abc_ObjIsCi(pObj)) return true;         // reached a PI
  if (!Abc_AigNodeIsAnd(pObj)) return false;  // constant node: no PI below
  if (ck.goodStamp[id] == ck.stamp) return ck.goodVal[id];
  bool res = Lsv_KlReachPi(ck, Abc_ObjFanin0(pObj)) ||
    Lsv_KlReachPi(ck, Abc_ObjFanin1(pObj));
  ck.goodStamp[id] = ck.stamp;
  ck.goodVal[id] = res;
  return res;
}

// Check (K1)-(K4) for the candidate (leaves, roots). Roots are AND nodes by
// construction. Returns true iff (U, V) is a KL cut, and stores the interior
// in ck.interior. Whenever (K1) and (K2) hold, size is set to the number of
// AND nodes reached from V without passing U (= |V| + |I(U, V)|), even if
// (K3) or (K4) fails; the enumeration uses it as an upper-bound base.
static bool Lsv_CheckKlCut(Lsv_KlChecker_t& ck, const std::vector<int>& roots,
  const std::vector<int>& leaves, int& size) {
  Abc_Ntk_t* pNtk = ck.pNtk;
  ++ck.stamp;
  const int s = ck.stamp;
  ck.interior.clear();

  for (int u : leaves) ck.inU[u] = s;
  for (int v : roots) {
    if (ck.inU[v] == s) return false; // (K1) U and V must be disjoint
    ck.inV[v] = s;
  }

  // (K2) Traverse from the roots towards the PIs, stopping at leaves. Roots
  // do not stop the traversal (a root may lie in the fanin cone of another).
  ck.stack.clear();
  for (int v : roots) {
    ck.visited[v] = s;
    ck.stack.push_back(Abc_NtkObj(pNtk, v));
  }
  while (!ck.stack.empty()) {
    Abc_Obj_t* pObj = ck.stack.back();
    ck.stack.pop_back();
    int id = Abc_ObjId(pObj);
    if (ck.inU[id] == s) { // a leaf: record it, do not go below it
      ck.reached[id] = s;
      continue;
    }
    if (Abc_ObjIsCi(pObj)) return false; // a PI reached without passing U
    if (!Abc_AigNodeIsAnd(pObj)) continue; // constant node
    if (ck.inV[id] != s) {
      ck.inInterior[id] = s;
      ck.interior.push_back(id);
    }
    for (int f = 0; f < 2; ++f) {
      Abc_Obj_t* pFanin = Abc_ObjFanin(pObj, f);
      int fid = Abc_ObjId(pFanin);
      if (ck.visited[fid] == s) continue;
      ck.visited[fid] = s;
      ck.stack.push_back(pFanin);
    }
  }

  size = static_cast<int>(roots.size() + ck.interior.size());

  // The checks below are ordered from cheap to expensive.
  // (K3, part 1) Every leaf is reached by the traversal above, i.e., there is
  // a leaf-free path from a root to it.
  for (int u : leaves)
    if (ck.reached[u] != s) return false;

  // (K4) Every fanout of an interior node is an interior node or a root, and
  // no interior node drives a PO. (Only looks at the fanouts of the interior.)
  for (int w : ck.interior) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, w);
    Abc_Obj_t* pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      if (Abc_ObjIsCo(pFanout)) return false;
      int fid = Abc_ObjId(pFanout);
      if (ck.inInterior[fid] != s && ck.inV[fid] != s) return false;
    }
  }

  // (K3, part 2) Every leaf has a leaf-free path to a PI. (May search deep
  // into the fanin cone, so it is done last.)
  for (int u : leaves) {
    Abc_Obj_t* pLeaf = Abc_NtkObj(pNtk, u);
    if (Abc_ObjIsCi(pLeaf)) continue;
    if (!Abc_AigNodeIsAnd(pLeaf)) return false;
    if (!Lsv_KlReachPi(ck, Abc_ObjFanin0(pLeaf)) &&
      !Lsv_KlReachPi(ck, Abc_ObjFanin1(pLeaf)))
      return false;
  }

  return true;
}

// Limits of the fixed-size dedup key (the assignment uses k <= 6, l <= 4).
static const int LSV_KL_MAXK = 8;
static const int LSV_KL_MAXL = 5;

// (roots, leaves) packed into a fixed-size array (unused slots are 0; node 0
// is the constant node, which is never a root or a leaf). Cheaper than a
// pair of vectors when millions of candidates are stored.
typedef std::array<int, LSV_KL_MAXK + LSV_KL_MAXL> Lsv_KlKey_t;
struct Lsv_KlKeyHash {
  size_t operator()(const Lsv_KlKey_t& key) const {
    uint64_t h = 1469598103934665603ULL; // FNV-1a
    for (int x : key) {
      h ^= static_cast<uint32_t>(x);
      h *= 1099511628211ULL;
    }
    return static_cast<size_t>(h ^ (h >> 32));
  }
};

// One (root, non-trivial cut) pair that can be chosen during the enumeration.
struct Lsv_KlCutRef_t {
  int pos;   // position of the root in Lsv_KlEnum_t::andIds
  int cut;   // index of the cut in the root's cut list
  int size;  // number of leaves
  int cone;  // Lsv_KlConeSize of the root w.r.t. this cut
  uint64_t sig; // signature of the leaves (see Lsv_KlSig)
};

// Cut signature: bit (id % 64) for every leaf. Two leaf sets A, B satisfy
// |A u B| >= popcount(sig(A) | sig(B)) (collisions only lower the count), so
// popcount > k proves |A u B| > k without merging.
static inline uint64_t Lsv_KlSig(const std::vector<int>& leaves) {
  uint64_t sig = 0;
  for (int x : leaves) sig |= 1ULL << (x & 63);
  return sig;
}

// Shared state of the KL cut enumeration.
struct Lsv_KlEnum_t {
  int k, l;                            // l: root limit of the current pass
  bool fKeepAll;                       // keep every KL cut, no pruning (-v)
  std::vector<int> andIds;             // candidate roots, by max cone (desc)
  std::vector<std::vector<Lsv_Cut_t>>* pCuts;
  std::vector<int> sufMax;             // sufMax[i] = max cone of andIds[i..]
  std::vector<Lsv_KlCutRef_t> refs;    // all (root, cut) pairs
  std::vector<std::vector<int>> bySize;    // bySize[s]: refs with s leaves,
                                           //   sorted by cone (descending)
  std::vector<std::vector<int>> byLeaf;    // byLeaf[id]: refs containing leaf id
  std::vector<int> refStamp;           // dedup of refs found through byLeaf
  int refStampCur;
  std::unordered_set<Lsv_KlKey_t, Lsv_KlKeyHash> seen;
  Lsv_KlChecker_t* pChecker;
  int best;                            // largest KL cut size found so far
  long nCandidates, nKlCuts;           // statistics
  std::vector<Lsv_KlCut_t> result;     // cuts of size best (or all, if fKeepAll)
};

// Number of AND nodes reached from pRoot without passing the leaves (the
// root and the interior of the single-root cone).
static int Lsv_KlConeSize(Lsv_KlChecker_t& ck, Abc_Obj_t* pRoot,
  const std::vector<int>& leaves) {
  ++ck.stamp;
  const int s = ck.stamp;
  for (int u : leaves) ck.inU[u] = s;
  int count = 0;
  ck.stack.clear();
  ck.visited[Abc_ObjId(pRoot)] = s;
  ck.stack.push_back(pRoot);
  while (!ck.stack.empty()) {
    Abc_Obj_t* pObj = ck.stack.back();
    ck.stack.pop_back();
    if (ck.inU[Abc_ObjId(pObj)] == s || !Abc_AigNodeIsAnd(pObj)) continue;
    ++count;
    for (int f = 0; f < 2; ++f) {
      Abc_Obj_t* pFanin = Abc_ObjFanin(pObj, f);
      if (ck.visited[Abc_ObjId(pFanin)] == s) continue;
      ck.visited[Abc_ObjId(pFanin)] = s;
      ck.stack.push_back(pFanin);
    }
  }
  return count;
}

static void Lsv_KlEnumRec(Lsv_KlEnum_t& e, int lastPos,
  std::vector<int>& roots, const std::vector<int>& curLeaves, int curCone,
  uint64_t curSig);

// Add the root/cut of ref to the current candidate (roots, curLeaves), check
// the result, and recurse.
//
// Pruning (only when not fKeepAll): if the final leaves are U' and a root r
// was added with cut C (C is a subset of U'), the nodes r contributes are
// within its cone w.r.t. C. Hence the size of any cut below this candidate is
// at most curCone + ref.cone + (remaining roots) * sufMax. A candidate whose
// bound is below the best size found so far cannot lead to a maximum KL cut.
// Ties are kept, since every maximum KL cut must be printed.
static void Lsv_KlTryRef(Lsv_KlEnum_t& e, const Lsv_KlCutRef_t& ref,
  std::vector<int>& roots, const std::vector<int>& curLeaves, int curCone,
  uint64_t curSig, std::vector<int>& merged) {
  const int remain = e.l - static_cast<int>(roots.size()); // >= 1
  if (!e.fKeepAll &&
    curCone + ref.cone + (remain - 1) * e.sufMax[ref.pos + 1] < e.best)
    return;
  if (__builtin_popcountll(curSig | ref.sig) > e.k) return; // |U| > k
  const int r = e.andIds[ref.pos];
  // A new root can never be a leaf (leaves only grow).
  if (std::binary_search(curLeaves.begin(), curLeaves.end(), r)) return;
  const std::vector<int>& cutLeaves = (*e.pCuts)[r][ref.cut].leaves;
  if (!Lsv_MergeCuts(curLeaves, cutLeaves, e.k, merged)) return;
  // (K1) If the leaves contain a root, adding more roots or leaves cannot
  // fix it.
  if (std::binary_search(merged.begin(), merged.end(), r)) return;
  for (int v : roots)
    if (std::binary_search(merged.begin(), merged.end(), v)) return;

  // roots is in choice (position) order; KL cuts use ascending node IDs
  std::vector<int> sortedRoots(roots);
  sortedRoots.push_back(r);
  std::sort(sortedRoots.begin(), sortedRoots.end());
  Lsv_KlKey_t key;
  key.fill(0);
  for (size_t t = 0; t < sortedRoots.size(); ++t) key[t] = sortedRoots[t];
  for (size_t t = 0; t < merged.size(); ++t) key[LSV_KL_MAXL + t] = merged[t];
  if (!e.seen.insert(key).second) return; // this candidate was already done

  int size = 0;
  ++e.nCandidates;
  if (Lsv_CheckKlCut(*e.pChecker, sortedRoots, merged, size)) {
    ++e.nKlCuts;
    if (!e.fKeepAll && size > e.best) e.result.clear();
    if (e.fKeepAll || size >= e.best) {
      Lsv_KlCut_t kc;
      kc.roots = sortedRoots;
      kc.leaves = merged;
      kc.size = size;
      e.result.push_back(kc);
    }
    if (size > e.best) e.best = size;
  }
  if (remain > 1) {
    roots.push_back(r);
    std::vector<int> leavesCopy(merged); // merged is reused by the caller
    Lsv_KlEnumRec(e, ref.pos, roots, leavesCopy, size, curSig | ref.sig);
    roots.pop_back();
  }
}

// Extend the candidate (roots, curLeaves) by one more root. Roots are chosen
// in the order of e.andIds (positions strictly increase), so every root set
// is generated in one order only. With L = curLeaves and free = k - |L|, a
// cut C of the new root fits (|L u C| <= k) only if
//   (A) |C| <= free, or
//   (B) |C| >  free and C shares a leaf with L.
// (A) is scanned through e.bySize (sorted by cone, so the bound check can
// stop early), (B) through the leaf index e.byLeaf. This avoids scanning all
// nodes for every candidate.
static void Lsv_KlEnumRec(Lsv_KlEnum_t& e, int lastPos,
  std::vector<int>& roots, const std::vector<int>& curLeaves, int curCone,
  uint64_t curSig) {
  const int remain = e.l - static_cast<int>(roots.size()); // >= 1
  const int nextMax = e.sufMax[lastPos + 1];
  if (!e.fKeepAll && curCone + remain * nextMax < e.best) return;
  std::vector<int> merged;

  if (roots.empty()) { // first root: every (root, cut) pair
    for (const Lsv_KlCutRef_t& ref : e.refs)
      Lsv_KlTryRef(e, ref, roots, curLeaves, curCone, curSig, merged);
    return;
  }

  const int nFree = e.k - static_cast<int>(curLeaves.size());
  // (A) small cuts
  for (int sz = 1; sz <= nFree && sz < static_cast<int>(e.bySize.size()); ++sz) {
    for (int id : e.bySize[sz]) {
      const Lsv_KlCutRef_t& ref = e.refs[id];
      if (!e.fKeepAll && curCone + ref.cone + (remain - 1) * nextMax < e.best)
        break; // the rest of this list has smaller cones
      if (ref.pos <= lastPos) continue;
      Lsv_KlTryRef(e, ref, roots, curLeaves, curCone, curSig, merged);
    }
  }
  // (B) larger cuts sharing a leaf with curLeaves
  const int stamp = ++e.refStampCur;
  for (int x : curLeaves) {
    for (int id : e.byLeaf[x]) {
      const Lsv_KlCutRef_t& ref = e.refs[id];
      if (ref.size <= nFree || ref.pos <= lastPos) continue;
      if (e.refStamp[id] == stamp) continue;
      e.refStamp[id] = stamp;
      Lsv_KlTryRef(e, ref, roots, curLeaves, curCone, curSig, merged);
    }
  }
}

// Step 1: enumerate the KL cuts with |U| <= k and |V| <= l. Returns the
// maximum KL cuts (or every KL cut when fKeepAll is set).
static std::vector<Lsv_KlCut_t> Lsv_EnumerateKlCuts(Abc_Ntk_t* pNtk, int k,
  int l, bool fKeepAll, int& maxSize, bool fStats) {
  std::vector<std::vector<Lsv_Cut_t>> cuts;
  Lsv_EnumerateKFeasibleCuts(pNtk, k, cuts);

  Lsv_KlChecker_t checker(pNtk);
  Lsv_KlEnum_t e;
  e.k = k;
  e.fKeepAll = fKeepAll;
  e.pCuts = &cuts;
  e.pChecker = &checker;
  e.best = 0;
  e.nCandidates = e.nKlCuts = 0;

  // Cone size of every non-trivial (root, cut) pair, and the largest cone of
  // every root.
  std::vector<std::pair<int, int>> byCone; // (-max cone, node ID)
  std::vector<std::vector<int>> coneOf(cuts.size());
  Abc_Obj_t* pNode;
  int i;
  Abc_AigForEachAnd(pNtk, pNode, i) {
    int r = Abc_ObjId(pNode);
    int best = 0;
    coneOf[r].assign(cuts[r].size(), 0);
    for (size_t j = 0; j < cuts[r].size(); ++j) {
      const std::vector<int>& lv = cuts[r][j].leaves;
      if (lv.size() == 1 && lv[0] == r) continue; // trivial cut
      coneOf[r][j] = Lsv_KlConeSize(checker, pNode, lv);
      best = std::max(best, coneOf[r][j]);
    }
    byCone.push_back(std::make_pair(-best, r));
  }
  // Roots with large cones first, so that sufMax drops quickly.
  std::sort(byCone.begin(), byCone.end());
  for (const auto& bc : byCone) e.andIds.push_back(bc.second);
  e.sufMax.assign(e.andIds.size() + 1, 0);
  for (size_t a = e.andIds.size(); a-- > 0;)
    e.sufMax[a] = std::max(e.sufMax[a + 1], -byCone[a].first);

  // All (root, cut) pairs, plus the size and leaf indices.
  e.bySize.assign(k + 1, std::vector<int>());
  e.byLeaf.assign(cuts.size(), std::vector<int>());
  for (size_t a = 0; a < e.andIds.size(); ++a) {
    int r = e.andIds[a];
    for (size_t j = 0; j < cuts[r].size(); ++j) {
      const std::vector<int>& lv = cuts[r][j].leaves;
      if (lv.size() == 1 && lv[0] == r) continue; // trivial cut
      Lsv_KlCutRef_t ref;
      ref.pos = static_cast<int>(a);
      ref.cut = static_cast<int>(j);
      ref.size = static_cast<int>(lv.size());
      ref.cone = coneOf[r][j];
      ref.sig = Lsv_KlSig(lv);
      int id = static_cast<int>(e.refs.size());
      e.refs.push_back(ref);
      e.bySize[ref.size].push_back(id);
      for (int x : lv) e.byLeaf[x].push_back(id);
    }
  }
  for (std::vector<int>& lst : e.bySize)
    std::stable_sort(lst.begin(), lst.end(), [&e](int a, int b) {
      return e.refs[a].cone > e.refs[b].cone;
    });
  e.refStamp.assign(e.refs.size(), 0);
  e.refStampCur = 0;

  // Iterative deepening on the number of roots: the maximum size found with
  // fewer roots is a valid lower bound, which makes the pruning effective
  // early. The last pass (lp = l) covers every KL cut and rebuilds the result.
  std::vector<int> roots;
  std::vector<int> noLeaves;
  for (int lp = fKeepAll ? l : 1; lp <= l; ++lp) {
    e.l = lp;
    e.seen.clear();
    e.result.clear();
    e.nCandidates = e.nKlCuts = 0;
    Lsv_KlEnumRec(e, -1, roots, noLeaves, 0, 0);
  }
  maxSize = e.best;
  if (fStats)
    Abc_Print(1, "# candidates: %ld, KL cuts: %ld (last pass), max size: %d, max cuts: %d\n",
      e.nCandidates, e.nKlCuts, e.best, static_cast<int>(e.result.size()));
  return e.result;
}

// Value of pObj when the leaves of the cut carry the values in leafVal (by
// node ID, valid where leafStamp == stamp). By (K2) every node reached from a
// root without passing a leaf is a function of the leaves only, so this
// recursion never reaches a PI. Results are memoized in val/valStamp.
static int Lsv_KlEvalFromLeaves(Abc_Obj_t* pObj, int stamp,
  const std::vector<int>& leafStamp, const std::vector<char>& leafVal,
  std::vector<int>& valStamp, std::vector<char>& val) {
  int id = Abc_ObjId(pObj);
  if (leafStamp[id] == stamp) return leafVal[id];
  if (valStamp[id] == stamp) return val[id];
  int res;
  if (!Abc_AigNodeIsAnd(pObj)) {
    res = 1; // the constant-1 node (a PI cannot be reached, see above)
  } else {
    int v0 = Lsv_KlEvalFromLeaves(Abc_ObjFanin0(pObj), stamp, leafStamp,
      leafVal, valStamp, val) ^ Abc_ObjFaninC0(pObj);
    int v1 = Lsv_KlEvalFromLeaves(Abc_ObjFanin1(pObj), stamp, leafStamp,
      leafVal, valStamp, val) ^ Abc_ObjFaninC1(pObj);
    res = v0 & v1;
  }
  valStamp[id] = stamp;
  val[id] = static_cast<char>(res);
  return res;
}

// Statistics of Step 2 (printed with -s).
struct Lsv_KlSatStats_t {
  long nSat, nUnsat;       // SAT calls by result
  long nBySim;             // questions answered by random simulation
  long nMiters;            // SAT networks built
  long nStructural;        // questions answered by strashing (mu == 0)
  long nQ1;                // Q1 SAT calls (u not seen in simulation)
  abctime tQ1;
  abctime tSim, tBuild, tSat, tUnsat;
};
static Lsv_KlSatStats_t s_KlSat;
static void Lsv_KlCountSat(int status, abctime t) {
  if (status == l_True) { ++s_KlSat.nSat; s_KlSat.tSat += t; }
  else { ++s_KlSat.nUnsat; s_KlSat.tUnsat += t; }
}

// Bit-parallel random simulation of the original network, shared by all
// cuts. Each node gets LSV_KL_SIM_WORDS 64-bit words (one bit per pattern).
static const int LSV_KL_SIM_WORDS = 32; // 2048 random patterns
struct Lsv_KlSim_t {
  int W;
  std::vector<uint64_t> val;    // val[id * W + w]: value of node id
  std::vector<int> topo;        // topological index of AND nodes, else -1
  std::vector<int> order;       // all AND node IDs in topological order
  // scratch for Lsv_KlSimFilter
  std::vector<uint64_t> forced; // values under forcing, valid if inTfo
  std::vector<char> inTfo;
};

static uint64_t Lsv_KlRand(uint64_t& state) { // xorshift64*, fixed seed
  state ^= state >> 12;
  state ^= state << 25;
  state ^= state >> 27;
  return state * 2685821657736338717ULL;
}

static void Lsv_KlSimInit(Abc_Ntk_t* pNtk, Lsv_KlSim_t& sim) {
  const int W = sim.W = LSV_KL_SIM_WORDS;
  const int nObj = Abc_NtkObjNumMax(pNtk) + 1;
  sim.val.assign(static_cast<size_t>(nObj) * W, 0);
  sim.topo.assign(nObj, -1);
  sim.forced.assign(static_cast<size_t>(nObj) * W, 0);
  sim.inTfo.assign(nObj, 0);

  uint64_t state = 0x9E3779B97F4A7C15ULL;
  int constId = Abc_ObjId(Abc_AigConst1(pNtk));
  for (int w = 0; w < W; ++w) sim.val[static_cast<size_t>(constId) * W + w] = ~0ULL;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i)
    for (int w = 0; w < W; ++w)
      sim.val[static_cast<size_t>(Abc_ObjId(pObj)) * W + w] = Lsv_KlRand(state);
  Vec_Ptr_t* vNodes = Abc_NtkDfs(pNtk, 1); // all AND nodes, topological
  Vec_PtrForEachEntry(Abc_Obj_t*, vNodes, pObj, i) {
    sim.topo[Abc_ObjId(pObj)] = i;
    sim.order.push_back(Abc_ObjId(pObj));
    const uint64_t* a = &sim.val[static_cast<size_t>(Abc_ObjFaninId0(pObj)) * W];
    const uint64_t* b = &sim.val[static_cast<size_t>(Abc_ObjFaninId1(pObj)) * W];
    uint64_t ca = Abc_ObjFaninC0(pObj) ? ~0ULL : 0, cb = Abc_ObjFaninC1(pObj) ? ~0ULL : 0;
    uint64_t* r = &sim.val[static_cast<size_t>(Abc_ObjId(pObj)) * W];
    for (int w = 0; w < W; ++w) r[w] = (a[w] ^ ca) & (b[w] ^ cb);
  }
  Vec_PtrFree(vNodes);
}

// Answer as many questions as possible by simulation. Everything it finds
// is a real witness:
//   produced[u] = 1  : some pattern gives U = u (so Q1 is SAT)
//   observable[u] bit c : forcing V to c changes a PO for some pattern with
//                         U = u (so Q2 is SAT, c is not in A(u))
// Questions it cannot decide are left to the SAT solver.
static bool s_KlNoSim = false; // -n: skip simulation (to test the SAT path)

static void Lsv_KlSimFilter(Abc_Ntk_t* pNtk, Lsv_KlSim_t& sim,
  const Lsv_KlCut_t& cut, std::vector<char>& produced,
  std::vector<unsigned>& observable) {
  const int W = sim.W;
  const int n = static_cast<int>(cut.leaves.size());
  const int m = static_cast<int>(cut.roots.size());
  const int nU = 1 << n;
  produced.assign(nU, 0);
  observable.assign(nU, 0);
  if (s_KlNoSim) return;

  // patterns of each leaf value u
  std::vector<uint64_t> uMask(static_cast<size_t>(nU) * W);
  for (int u = 0; u < nU; ++u) {
    for (int w = 0; w < W; ++w) {
      uint64_t x = ~0ULL;
      for (int t = 0; t < n; ++t) {
        uint64_t lv = sim.val[static_cast<size_t>(cut.leaves[t]) * W + w];
        x &= ((u >> (n - 1 - t)) & 1) ? lv : ~lv;
      }
      uMask[static_cast<size_t>(u) * W + w] = x;
      if (x) produced[u] = 1;
    }
  }

  // transitive fanout of V (AND nodes), in topological order, and the POs
  // it reaches
  std::vector<int> tfo;
  std::vector<int> stack(cut.roots.begin(), cut.roots.end());
  for (int v : cut.roots) sim.inTfo[v] = 1;
  while (!stack.empty()) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk, stack.back());
    stack.pop_back();
    tfo.push_back(Abc_ObjId(pObj));
    Abc_Obj_t* pFanout;
    int j;
    Abc_ObjForEachFanout(pObj, pFanout, j) {
      int fid = Abc_ObjId(pFanout);
      if (!Abc_AigNodeIsAnd(pFanout) || sim.inTfo[fid]) continue;
      sim.inTfo[fid] = 1;
      stack.push_back(fid);
    }
  }
  std::sort(tfo.begin(), tfo.end(),
    [&sim](int a, int b) { return sim.topo[a] < sim.topo[b]; });
  std::vector<int> pos; // IDs of the PO drivers in the TFO (or roots)
  std::vector<int> posCompl;
  Abc_Obj_t* pPo;
  int i;
  Abc_NtkForEachPo(pNtk, pPo, i) {
    int did = Abc_ObjFaninId0(pPo);
    if (sim.inTfo[did]) {
      pos.push_back(did);
      posCompl.push_back(Abc_ObjFaninC0(pPo));
    }
  }
  std::vector<int> rootIdx; // index of each TFO node in cut.roots, or -1
  for (int id : tfo) {
    std::vector<int>::const_iterator it =
      std::find(cut.roots.begin(), cut.roots.end(), id);
    rootIdx.push_back(it == cut.roots.end() ? -1 : static_cast<int>(it - cut.roots.begin()));
  }

  std::vector<uint64_t> diff(W);
  for (int c = 0; c < (1 << m); ++c) {
    for (size_t t = 0; t < tfo.size(); ++t) {
      uint64_t* r = &sim.forced[static_cast<size_t>(tfo[t]) * W];
      if (rootIdx[t] >= 0) { // a root: forced to its bit of c
        uint64_t v = ((c >> (m - 1 - rootIdx[t])) & 1) ? ~0ULL : 0;
        for (int w = 0; w < W; ++w) r[w] = v;
        continue;
      }
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk, tfo[t]);
      int f0 = Abc_ObjFaninId0(pObj), f1 = Abc_ObjFaninId1(pObj);
      const uint64_t* a = sim.inTfo[f0] ? &sim.forced[static_cast<size_t>(f0) * W]
        : &sim.val[static_cast<size_t>(f0) * W];
      const uint64_t* b = sim.inTfo[f1] ? &sim.forced[static_cast<size_t>(f1) * W]
        : &sim.val[static_cast<size_t>(f1) * W];
      uint64_t ca = Abc_ObjFaninC0(pObj) ? ~0ULL : 0, cb = Abc_ObjFaninC1(pObj) ? ~0ULL : 0;
      for (int w = 0; w < W; ++w) r[w] = (a[w] ^ ca) & (b[w] ^ cb);
    }
    // patterns where some PO changes (the PO complement cancels out)
    std::fill(diff.begin(), diff.end(), 0);
    for (int did : pos)
      for (int w = 0; w < W; ++w)
        diff[w] |= sim.forced[static_cast<size_t>(did) * W + w] ^
          sim.val[static_cast<size_t>(did) * W + w];
    for (int u = 0; u < nU; ++u) {
      if (!produced[u]) continue;
      for (int w = 0; w < W; ++w) {
        if (uMask[static_cast<size_t>(u) * W + w] & diff[w]) {
          observable[u] |= 1u << c;
          break;
        }
      }
    }
  }
  for (int id : tfo) sim.inTfo[id] = 0; // restore scratch
}

// SAT instance of one cut: an AIG with POs
//   u_1..u_n            (the leaves, from the original network)
//   mu_1..mu_P          (mu_p = 1 iff some PO differs between N[V <- a_p]
//                        and N[V <- b_p], for pairs[p] = (a_p, b_p))
// No PO is asserted; the questions are asked with assumptions.
struct Lsv_KlSatNet_t {
  Abc_Ntk_t* pNew;
  Aig_Man_t* pAig;
  Cnf_Dat_t* pCnf;
  sat_solver* pSat;           // NULL if the CNF is trivially unsatisfiable
  std::vector<int> varU, varMu;
  std::vector<char> muConst0; // mu_p is constant 0 after strashing
  Lsv_KlSatNet_t() : pNew(NULL), pAig(NULL), pCnf(NULL), pSat(NULL) {}
};

static void Lsv_KlFreeSatNet(Lsv_KlSatNet_t& net) {
  if (net.pSat) sat_solver_delete(net.pSat);
  if (net.pCnf) Cnf_DataFree(net.pCnf);
  if (net.pAig) Aig_ManStop(net.pAig);
  if (net.pNew) Abc_NtkDelete(net.pNew);
  net = Lsv_KlSatNet_t();
}

static void Lsv_KlBuildSatNet(Abc_Ntk_t* pNtk, const Lsv_KlSim_t& sim,
  const Lsv_KlCut_t& cut, const std::vector<std::pair<int, int>>& pairs,
  Lsv_KlSatNet_t& net) {
  abctime clkBuild = Abc_Clock();
  ++s_KlSat.nMiters;
  const int n = static_cast<int>(cut.leaves.size());
  const int m = static_cast<int>(cut.roots.size());
  const int nObj = Abc_NtkObjNumMax(pNtk) + 1;
  Abc_Ntk_t* pNew = net.pNew = Abc_NtkAlloc(ABC_NTK_STRASH, ABC_FUNC_AIG, 1);
  pNew->pName = Extra_UtilStrsav("lsv_kl_miter");
  Abc_Aig_t* pMan = (Abc_Aig_t*)pNew->pManFunc;
  Abc_Obj_t* pConst1 = Abc_AigConst1(pNew);

  // copy of the original network
  std::vector<Abc_Obj_t*> cpO(nObj, NULL);
  cpO[Abc_ObjId(Abc_AigConst1(pNtk))] = pConst1;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPi(pNtk, pObj, i) cpO[Abc_ObjId(pObj)] = Abc_NtkCreatePi(pNew);
  for (int id : sim.order) {
    pObj = Abc_NtkObj(pNtk, id);
    cpO[id] = Abc_AigAnd(pMan,
      Abc_ObjNotCond(cpO[Abc_ObjFaninId0(pObj)], Abc_ObjFaninC0(pObj)),
      Abc_ObjNotCond(cpO[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC1(pObj)));
  }
  for (int t = 0; t < n; ++t)
    Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), cpO[cut.leaves[t]]);

  if (!pairs.empty()) {
    // transitive fanout of V in topological order; only these nodes differ
    // between the forced copies, everything else is taken from cpO
    std::vector<char> inTfo(nObj, 0);
    std::vector<int> tfo, stack(cut.roots.begin(), cut.roots.end());
    for (int v : cut.roots) inTfo[v] = 1;
    while (!stack.empty()) {
      Abc_Obj_t* pCur = Abc_NtkObj(pNtk, stack.back());
      stack.pop_back();
      tfo.push_back(Abc_ObjId(pCur));
      Abc_Obj_t* pFanout;
      int j;
      Abc_ObjForEachFanout(pCur, pFanout, j) {
        int fid = Abc_ObjId(pFanout);
        if (!Abc_AigNodeIsAnd(pFanout) || inTfo[fid]) continue;
        inTfo[fid] = 1;
        stack.push_back(fid);
      }
    }
    std::sort(tfo.begin(), tfo.end(),
      [&sim](int a, int b) { return sim.topo[a] < sim.topo[b]; });
    std::vector<int> rootIdx(nObj, -1);
    for (int j = 0; j < m; ++j) rootIdx[cut.roots[j]] = j;

    // N[V <- c] restricted to the TFO; returns the copies through cp
    std::vector<Abc_Obj_t*> cpA(nObj, NULL), cpB(nObj, NULL);
    auto buildForced = [&](int c, std::vector<Abc_Obj_t*>& cp) {
      for (int id : tfo) {
        if (rootIdx[id] >= 0) {
          cp[id] = Abc_ObjNotCond(pConst1, !((c >> (m - 1 - rootIdx[id])) & 1));
          continue;
        }
        Abc_Obj_t* pNode = Abc_NtkObj(pNtk, id);
        int f0 = Abc_ObjFaninId0(pNode), f1 = Abc_ObjFaninId1(pNode);
        cp[id] = Abc_AigAnd(pMan,
          Abc_ObjNotCond(inTfo[f0] ? cp[f0] : cpO[f0], Abc_ObjFaninC0(pNode)),
          Abc_ObjNotCond(inTfo[f1] ? cp[f1] : cpO[f1], Abc_ObjFaninC1(pNode)));
      }
    };
    for (const std::pair<int, int>& pr : pairs) {
      buildForced(pr.first, cpA);
      buildForced(pr.second, cpB);
      Abc_Obj_t* pMu = Abc_ObjNot(pConst1); // constant 0
      Abc_NtkForEachPo(pNtk, pObj, i) {
        int did = Abc_ObjFaninId0(pObj);
        if (!inTfo[did]) continue; // same driver in both copies
        pMu = Abc_AigOr(pMan, pMu, Abc_AigXor(pMan, cpA[did], cpB[did]));
      }
      net.muConst0.push_back(pMu == Abc_ObjNot(pConst1));
      Abc_ObjAddFanin(Abc_NtkCreatePo(pNew), pMu);
    }
  }
  Abc_NtkAddDummyPiNames(pNew);
  Abc_NtkAddDummyPoNames(pNew);

  net.pAig = Abc_NtkToDar(pNew, 0, 0);
  if (net.pAig == NULL) {
    Abc_Print(-1, "lsv_kl_flex: Abc_NtkToDar failed.\n");
    s_KlSat.tBuild += Abc_Clock() - clkBuild;
    return;
  }
  net.pCnf = Cnf_Derive(net.pAig, Aig_ManCoNum(net.pAig));
  net.pSat = (sat_solver*)Cnf_DataWriteIntoSolver(net.pCnf, 1, 0);
  for (int t = 0; t < n; ++t)
    net.varU.push_back(net.pCnf->pVarNums[Aig_ManCo(net.pAig, t)->Id]);
  for (size_t p = 0; p < pairs.size(); ++p)
    net.varMu.push_back(net.pCnf->pVarNums[Aig_ManCo(net.pAig, n + static_cast<int>(p))->Id]);
  s_KlSat.tBuild += Abc_Clock() - clkBuild;
}

// Step 2: compute the flexibility of one KL cut.
// masks[u] gets bit c set iff c is in A(u).
//  1. Random simulation answers most questions (see Lsv_KlSimFilter).
//  2. The original root value c0 is determined by u alone (K2) and is always
//     in A(u); it is computed directly instead of asking the solver (that
//     would mean proving two copies of the network equivalent, which can be
//     very hard, e.g., on multipliers).
//  3. Only the questions left are asked to SAT (see Lsv_KlBuildSatNet).
static void Lsv_ComputeKlFlex(Abc_Ntk_t* pNtk, const Lsv_KlCut_t& cut,
  Lsv_KlSim_t& sim, std::vector<unsigned>& masks) {
  const int n = static_cast<int>(cut.leaves.size());
  const int m = static_cast<int>(cut.roots.size());
  const int nU = 1 << n;
  // 2^m-bit mask of all root values (m = 5 gives 32 bits, avoid 1u << 32)
  const unsigned fullMask = (m >= 5) ? 0xFFFFFFFFu : ((1u << (1 << m)) - 1u);
  masks.assign(nU, fullMask);
  const int nObj = Abc_NtkObjNumMax(pNtk) + 1;

  // ---- 1. simulation ----
  abctime clkSim = Abc_Clock();
  std::vector<char> produced;
  std::vector<unsigned> observable;
  Lsv_KlSimFilter(pNtk, sim, cut, produced, observable);

  // ---- 2. original root values ----
  std::vector<int> c0(nU, 0);
  {
    std::vector<int> leafStamp(nObj, 0), valStamp(nObj, 0);
    std::vector<char> leafVal(nObj, 0), val(nObj, 0);
    for (int u = 0; u < nU; ++u) {
      const int stamp = u + 1;
      for (int t = 0; t < n; ++t) {
        leafStamp[cut.leaves[t]] = stamp;
        leafVal[cut.leaves[t]] = static_cast<char>((u >> (n - 1 - t)) & 1);
      }
      for (int j = 0; j < m; ++j)
        c0[u] = (c0[u] << 1) | Lsv_KlEvalFromLeaves(Abc_NtkObj(pNtk, cut.roots[j]),
          stamp, leafStamp, leafVal, valStamp, val);
    }
  }
  // What is still unknown?
  bool needSat = false;
  for (int u = 0; u < nU; ++u) {
    if (!produced[u]) { needSat = true; continue; }
    unsigned known = observable[u] | (1u << c0[u]);
    masks[u] = fullMask & ~observable[u];
    s_KlSat.nBySim += 1 + __builtin_popcount(observable[u]);
    if ((known & fullMask) != fullMask) needSat = true;
  }
  s_KlSat.tSim += Abc_Clock() - clkSim;
  if (!needSat) return;

  // ---- 3. SAT for the remaining questions ----
  // Phase 1 (Q1): is u produced? Only for u not seen in simulation.
  bool needQ1 = false;
  for (int u = 0; u < nU; ++u)
    if (!produced[u]) needQ1 = true;
  if (needQ1) {
    Lsv_KlSatNet_t net;
    std::vector<std::pair<int, int>> noPairs;
    Lsv_KlBuildSatNet(pNtk, sim, cut, noPairs, net);
    std::vector<int> lits(n);
    for (int u = 0; u < nU; ++u) {
      if (produced[u]) continue;
      int status = l_False; // a NULL solver means the CNF is unsatisfiable
      if (net.pSat != NULL) {
        for (int t = 0; t < n; ++t)
          lits[t] = Abc_Var2Lit(net.varU[t], !((u >> (n - 1 - t)) & 1));
        abctime clk = Abc_Clock();
        status = sat_solver_solve(net.pSat, &lits[0], &lits[0] + n, 0, 0, 0, 0);
        Lsv_KlCountSat(status, Abc_Clock() - clk);
        ++s_KlSat.nQ1;
        s_KlSat.tQ1 += Abc_Clock() - clk;
      }
      if (status == l_True) {
        produced[u] = 1;
        masks[u] = fullMask; // Q2 below decides the other values
      }
      // else: unproduced, A(u) = all values (masks[u] is already full)
    }
    Lsv_KlFreeSatNet(net);
  }

  // Phase 2 (Q2): which (c0, c) pairs are still undecided?
  // By (K2), U(x) = u implies V(x) = c0(u), so forcing the roots to c0(u)
  // changes nothing: Z(x) = Z_{V<-c0(u)}(x). Hence
  //   c is not in A(u)  iff  exists x: U(x) = u and Z_{V<-c}(x) != Z_{V<-c0}(x).
  // Both sides have constant roots, so the miter of the pair (c0, c) is
  // simplified by constant propagation and structural hashing; the solver
  // never has to prove the network equivalent to a copy of itself.
  const int nC = 1 << m;
  std::vector<int> pairIdx(nC * nC, -1); // (c0 * nC + c) -> index in pairs
  std::vector<std::pair<int, int>> pairs;
  for (int u = 0; u < nU; ++u) {
    if (!produced[u]) continue;
    for (int c = 0; c < nC; ++c) {
      if (c == c0[u] || ((observable[u] >> c) & 1)) continue;
      int key = c0[u] * nC + c;
      if (pairIdx[key] < 0) {
        pairIdx[key] = static_cast<int>(pairs.size());
        pairs.push_back(std::make_pair(c0[u], c));
      }
    }
  }
  if (pairs.empty()) return;

  Lsv_KlSatNet_t net;
  Lsv_KlBuildSatNet(pNtk, sim, cut, pairs, net);
  std::vector<int> lits(n + 1);
  for (int u = 0; u < nU; ++u) {
    if (!produced[u]) continue;
    for (int t = 0; t < n; ++t)
      lits[t] = net.pSat ? Abc_Var2Lit(net.varU[t], !((u >> (n - 1 - t)) & 1)) : 0;
    for (int c = 0; c < nC; ++c) {
      if (c == c0[u] || ((observable[u] >> c) & 1)) continue;
      int pi = pairIdx[c0[u] * nC + c];
      if (net.muConst0[pi]) { ++s_KlSat.nStructural; continue; } // allowed
      if (net.pSat == NULL) continue; // CNF unsatisfiable: allowed
      lits[n] = Abc_Var2Lit(net.varMu[pi], 0);
      abctime clk = Abc_Clock();
      int status = sat_solver_solve(net.pSat, &lits[0], &lits[0] + n + 1,
        0, 0, 0, 0);
      Lsv_KlCountSat(status, Abc_Clock() - clk);
      if (status == l_True) masks[u] &= ~(1u << c); // observable
    }
  }
  Lsv_KlFreeSatNet(net);
}

static void Lsv_PrintKlCut(const Lsv_KlCut_t& cut,
  const std::vector<unsigned>& masks, bool fPrintSize) {
  for (size_t j = 0; j < cut.roots.size(); ++j)
    printf(j ? " %d" : "%d", cut.roots[j]);
  printf(":");
  for (int u : cut.leaves) printf(" %d", u);
  printf(":");
  for (unsigned mask : masks) printf(" %X", mask);
  if (fPrintSize) printf("   (size %d)", cut.size);
  printf("\n");
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int c;
  bool fVerbose = false;
  bool fStats = false;
  s_KlNoSim = false;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "vsnh")) != EOF) {
    switch (c) {
    case 'v':
      fVerbose = true;
      break;
    case 's':
      fStats = true;
      break;
    case 'n':
      s_KlNoSim = true;
      break;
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
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Expecting an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (argc != globalUtilOptind + 2) {
    goto usage;
  }

  {
    int k = atoi(argv[globalUtilOptind]);
    int l = atoi(argv[globalUtilOptind + 1]);
    if (k < 1 || l < 1) {
      Abc_Print(-1, "Invalid k = %d, l = %d: both must be >= 1.\n", k, l);
      return 1;
    }
    if (k > LSV_KL_MAXK || l > LSV_KL_MAXL) {
      Abc_Print(-1, "k = %d or l = %d is too large (limits: k <= %d, l <= %d).\n", k, l, LSV_KL_MAXK, LSV_KL_MAXL);
      return 1;
    }

    int maxSize = 0;
    s_KlSat = Lsv_KlSatStats_t();
    abctime clk = Abc_Clock();
    std::vector<Lsv_KlCut_t> klCuts =
      Lsv_EnumerateKlCuts(pNtk, k, l, fVerbose, maxSize, fStats);
    if (fStats) {
      ABC_PRT("Step 1 (enumeration)", Abc_Clock() - clk);
      fflush(stdout);
    }
    clk = Abc_Clock();
    std::vector<unsigned> masks;
    Lsv_KlSim_t sim;
    if (!klCuts.empty()) Lsv_KlSimInit(pNtk, sim);
    for (const Lsv_KlCut_t& cut : klCuts) {
      if (!fVerbose && cut.size != maxSize) continue;
      Lsv_KlSatStats_t before = s_KlSat;
      abctime clkCut = Abc_Clock();
      Lsv_ComputeKlFlex(pNtk, cut, sim, masks);
      if (fStats && Abc_Clock() - clkCut > CLOCKS_PER_SEC) { // slow cut
        Abc_Print(1, "  [slow cut %.1f s] |V|=%d |U|=%d Q1: %ld calls %.1f s, sat %ld, unsat %ld, build %.1f s\n",
          1.0 * (Abc_Clock() - clkCut) / CLOCKS_PER_SEC,
          static_cast<int>(cut.roots.size()), static_cast<int>(cut.leaves.size()),
          s_KlSat.nQ1 - before.nQ1, 1.0 * (s_KlSat.tQ1 - before.tQ1) / CLOCKS_PER_SEC,
          s_KlSat.nSat - before.nSat, s_KlSat.nUnsat - before.nUnsat,
          1.0 * (s_KlSat.tBuild - before.tBuild) / CLOCKS_PER_SEC);
        fflush(stdout);
      }
      Lsv_PrintKlCut(cut, masks, fVerbose);
    }
    if (fStats) {
      ABC_PRT("Step 2 (SAT)", Abc_Clock() - clk);
      Abc_Print(1, "  answered by simulation: %ld, by strashing: %ld, SAT networks: %ld\n",
        s_KlSat.nBySim, s_KlSat.nStructural, s_KlSat.nMiters);
      Abc_Print(1, "  SAT calls: %ld sat, %ld unsat (Q1: %ld calls, %.2f sec)\n",
        s_KlSat.nSat, s_KlSat.nUnsat, s_KlSat.nQ1, 1.0 * s_KlSat.tQ1 / CLOCKS_PER_SEC);
      ABC_PRT("  simulation ", s_KlSat.tSim);
      ABC_PRT("  miter + CNF", s_KlSat.tBuild);
      ABC_PRT("  sat calls  ", s_KlSat.tSat);
      ABC_PRT("  unsat calls", s_KlSat.tUnsat);
    }
    if (fVerbose)
      printf("# KL cuts: %d, maximum size: %d\n",
        static_cast<int>(klCuts.size()), maxSize);
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-vsnh] <k> <l>\n");
  Abc_Print(-2, "\t        print the maximum KL cuts (|U| <= k, |V| <= l) and their flexibility\n");
  Abc_Print(-2, "\t-v    : print all KL cuts with their sizes (for debugging)\n");
  Abc_Print(-2, "\t-s    : print statistics and runtime\n");
  Abc_Print(-2, "\t-n    : no random simulation in step 2 (for testing)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
