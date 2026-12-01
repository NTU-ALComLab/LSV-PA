#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"

#include "lsvCut.h"

static int Lsv_CommandCutTt(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);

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
  char* pEnd;
  long k;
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
  if (argc - globalUtilOptind != 1) goto usage;
  k = strtol(argv[globalUtilOptind], &pEnd, 10);
  if (pEnd == argv[globalUtilOptind] || *pEnd != '\0' || k < 2 || k > 6)
    goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "An AIG is required; run strash first.\n");
    return 1;
  }
  return Lsv_NtkCutTt(pNtk, (int)k);

usage:
  Abc_Print(-2, "usage: lsv_cut_tt [-h] <k>\n");
  Abc_Print(-2, "\t        prints truth tables of k-feasible cuts\n");
  Abc_Print(-2, "\t k    : cut size limit (2 <= k <= 6)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

int Lsv_CommandCutBddSize(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  char* pEnd;
  long k;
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
  if (argc - globalUtilOptind != 1) goto usage;
  k = strtol(argv[globalUtilOptind], &pEnd, 10);
  if (pEnd == argv[globalUtilOptind] || *pEnd != '\0' || k < 2 || k > 6)
    goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "An AIG is required; run strash first.\n");
    return 1;
  }
  return Lsv_NtkCutBddSize(pNtk, (int)k);

usage:
  Abc_Print(-2, "usage: lsv_cut_bddsize [-h] <k>\n");
  Abc_Print(-2, "\t        prints BDD sizes of k-feasible cuts\n");
  Abc_Print(-2, "\t k    : cut size limit (2 <= k <= 6)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

static bool Lsv_ParseInt(const char* s, long lo, long hi, long* pValue) {
  char* pEnd;
  *pValue = strtol(s, &pEnd, 10);
  return pEnd != s && *pEnd == '\0' && *pValue >= lo && *pValue <= hi;
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  long k, l;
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
  if (argc - globalUtilOptind != 2) goto usage;
  if (!Lsv_ParseInt(argv[globalUtilOptind], 1, 6, &k) ||
      !Lsv_ParseInt(argv[globalUtilOptind + 1], 1, 4, &l))
    goto usage;
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "An AIG is required; run strash first.\n");
    return 1;
  }
  return Lsv_NtkKlFlex(pNtk, (int)k, (int)l);

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        prints the flexibility of every maximum KL cut\n");
  Abc_Print(-2, "\t k    : maximum number of leaves (1 <= k <= 6)\n");
  Abc_Print(-2, "\t l    : maximum number of roots (1 <= l <= 4)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
