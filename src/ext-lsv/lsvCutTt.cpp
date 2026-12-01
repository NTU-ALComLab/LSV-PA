#include "lsvCuts.h"

#include "base/abc/abc.h"
#include "base/main/main.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

static int Lsv_FindCutVariable(
    const Lsv_Cut& cut,
    int nodeId) {
  auto it = std::lower_bound(cut.begin(), cut.end(), nodeId);

  if (it == cut.end() || *it != nodeId) {
    return -1;
  }

  return static_cast<int>(it - cut.begin());
}

static unsigned Lsv_EvalNode(
    Abc_Obj_t* pNode,
    uint64_t assignment,
    const Lsv_Cut& cut);

static unsigned Lsv_EvalLiteral(
    Abc_Obj_t* pLiteral,
    uint64_t assignment,
    const Lsv_Cut& cut) {
  Abc_Obj_t* pRegular = Abc_ObjRegular(pLiteral);

  unsigned value =
      Lsv_EvalNode(pRegular, assignment, cut);

  if (Abc_ObjIsComplement(pLiteral)) {
    value ^= 1U;
  }

  return value;
}

static unsigned Lsv_EvalNode(
    Abc_Obj_t* pNode,
    uint64_t assignment,
    const Lsv_Cut& cut) {
  Abc_Obj_t* pRegular = Abc_ObjRegular(pNode);
  int nodeId = Abc_ObjId(pRegular);

  // Leaf in the cut: its variable value comes from the assignment.
  // The first leaf (smallest node ID) is the most significant bit of
  // the assignment index, so bit position = cut.size() - 1 - varIndex.
  int varIndex = Lsv_FindCutVariable(cut, nodeId);

  if (varIndex >= 0) {
    int msbIndex = static_cast<int>(cut.size()) - 1 - varIndex;
    return static_cast<unsigned>(
        (assignment >> msbIndex) & 1ULL);
  }

  if (Abc_AigNodeIsConst(pRegular)) {
    return 1;
  }

  if (Abc_ObjIsNode(pRegular)) {
    Abc_Obj_t* pFanin0 = Abc_ObjChild0(pRegular);
    Abc_Obj_t* pFanin1 = Abc_ObjChild1(pRegular);

    unsigned value0 =
        Lsv_EvalLiteral(pFanin0, assignment, cut);

    unsigned value1 =
        Lsv_EvalLiteral(pFanin1, assignment, cut);

    return value0 & value1;
  }

  if (Abc_ObjIsPi(pRegular)) {
    Abc_Print(
        -1,
        "Error: PI %d is not present in the cut.\n",
        nodeId);
    return 0;
  }

  return 0;
}

static uint64_t Lsv_CutTruthTable(
    Abc_Obj_t* pRoot,
    const Lsv_Cut& cut) {
  uint64_t truthTable = 0;
  uint64_t nAssignments = 1ULL << cut.size();

  for (uint64_t assignment = 0;
       assignment < nAssignments;
       ++assignment) {
    unsigned value =
        Lsv_EvalNode(pRoot, assignment, cut);

    if (value) {
      truthTable |= 1ULL << assignment;
    }
  }

  return truthTable;
}

int Lsv_CutTt(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);

  if (pNtk == nullptr) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }

  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The current network is not an AIG. Run strash first.\n");
    return 1;
  }

  if (argc != 2 ||
      argv[1] == nullptr ||
      argv[1][0] == '-') {
    Abc_Print(-2, "usage: lsv_cut_tt <k>\n");
    Abc_Print(-2, "\tEnumerate all k-feasible cuts of AIG nodes.\n");
    return 1;
  }

  char* end = nullptr;
  long kLong = std::strtol(argv[1], &end, 10);

  if (end == argv[1] ||
      *end != '\0' ||
      kLong < 1 ||
      kLong > 6) {
    Abc_Print(-1, "Error: k must be an integer in the range 1..6.\n");
    return 1;
  }

  int k = static_cast<int>(kLong);

  const int maxObjectId = Abc_NtkObjNumMax(pNtk);

  Lsv_AllCuts allCuts(maxObjectId);
  std::vector<char> computed(maxObjectId, 0);

  Abc_Obj_t* pNode;
  int i;

  Abc_NtkForEachNode(pNtk, pNode, i) {
    const Lsv_CutList& cuts =
        Lsv_ComputeCuts(pNode, k, allCuts, computed);

    for (const Lsv_Cut& cut : cuts) {
      uint64_t truthTable =
          Lsv_CutTruthTable(pNode, cut);

      std::printf("%d:", Abc_ObjId(pNode));

      for (int leafId : cut) {
        std::printf(" %d", leafId);
      }

      std::printf(": %llX\n",
                  static_cast<unsigned long long>(truthTable));
    }
  }

  return 0;
}
