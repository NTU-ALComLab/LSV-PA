#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "lsvCut.h"
#include "lsvKlFlex.h"

#include <cerrno>
#include <cstdlib>

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

static int Lsv_ParseRange(const char* pArg, int lo, int hi, int* pVal) {
  char* pEnd = NULL;
  errno = 0;
  long value = strtol(pArg, &pEnd, 10);
  if (errno || pArg == NULL || pArg[0] == '\0' || pEnd == NULL || pEnd[0] != '\0' ||
      value < lo || value > hi)
    return 0;
  *pVal = (int)value;
  return 1;
}

static int Lsv_ParseK(const char* pArg, int* pK) {
  char* pEnd = NULL;
  errno = 0;
  long value = strtol(pArg, &pEnd, 10);
  if (errno || pArg[0] == '\0' || pEnd[0] != '\0' || value < 2 || value > 6)
    return 0;
  *pK = (int)value;
  return 1;
}

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_tt", Lsv_CommandCutTt, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_cut_bddsize", Lsv_CommandCutBddSize, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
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

int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv) {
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
  if (argc != globalUtilOptind + 1) goto usage;
  {
    int nK;
    if (!Lsv_ParseK(argv[globalUtilOptind], &nK)) {
      Abc_Print(-1, "k must be an integer in [2, 6].\n");
      return 1;
    }
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "The current network is not an AIG. Run \"strash\".\n");
      return 1;
    }
    Lsv_NtkCutTt(pNtk, nK);
    return 0;
  }

usage:
  Abc_Print(-2, "usage: lsv_cut_tt <k>\n");
  Abc_Print(-2, "\t        enumerate k-feasible cuts of internal AIG nodes and print truth tables\n");
  Abc_Print(-2, "\t<k>   : cut size bound (2 <= k <= 6)\n");
  return 1;
}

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
  if (argc != globalUtilOptind + 1) goto usage;
  {
    int nK;
    if (!Lsv_ParseK(argv[globalUtilOptind], &nK)) {
      Abc_Print(-1, "k must be an integer in [2, 6].\n");
      return 1;
    }
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "The current network is not an AIG. Run \"strash\".\n");
      return 1;
    }
    Lsv_NtkCutBddSize(pNtk, nK);
    return 0;
  }

usage:
  Abc_Print(-2, "usage: lsv_cut_bddsize <k>\n");
  Abc_Print(-2, "\t        enumerate k-feasible cuts of internal AIG nodes and print ROBDD sizes\n");
  Abc_Print(-2, "\t<k>   : cut size bound (2 <= k <= 6)\n");
  return 1;
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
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
  if (argc != globalUtilOptind + 2) goto usage;
  {
    int nK, nL;
    if (!Lsv_ParseRange(argv[globalUtilOptind], 2, 6, &nK) ||
        !Lsv_ParseRange(argv[globalUtilOptind + 1], 1, 4, &nL)) {
      Abc_Print(-1, "k must be an integer in [2, 6] and l an integer in [1, 4].\n");
      return 1;
    }
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "The current network is not an AIG. Run \"strash\".\n");
      return 1;
    }
    Lsv_NtkKlFlex(pNtk, nK, nL);
    return 0;
  }

usage:
  Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
  Abc_Print(-2, "\t        print maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : leaf bound (2 <= k <= 6)\n");
  Abc_Print(-2, "\t<l>   : root bound (1 <= l <= 4)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
