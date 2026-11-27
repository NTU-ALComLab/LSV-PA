#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "ext-lsv/lsvCut.h"
#include "ext-lsv/lsvFlex.h"
#include "ext-lsv/lsvKl.h"

#include <cstdlib>
#include <cstring>

static int Lsv_CommandPrintNodes(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandLsv(Abc_Frame_t* pAbc, int argc, char** argv);
static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_print_nodes", Lsv_CommandPrintNodes, 0);
  Cmd_CommandAdd(pAbc, "LSV", "lsv", Lsv_CommandLsv, 0);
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

int Lsv_CommandLsv(Abc_Frame_t* pAbc, int argc, char** argv) {
  const bool isTt =
      argc == 4 && strcmp(argv[1], "cut") == 0 && strcmp(argv[2], "tt") == 0;
  const bool isBdd = argc == 4 && strcmp(argv[1], "cut") == 0 &&
                     strcmp(argv[2], "bddsize") == 0;
  if (isTt || isBdd) {
    Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "Network is not structurally hashed. Run strash first.\n");
      return 1;
    }
    char* end = nullptr;
    long k = strtol(argv[3], &end, 10);
    if (end == argv[3] || *end != '\0' || k < 1 || k > 6) {
      Abc_Print(-1, "k must be an integer from 1 to 6.\n");
      return 1;
    }
    if (isTt) {
      Lsv_PrintCutTruth(pNtk, (int)k);
    } else {
      Lsv_PrintCutBddSize(pNtk, (int)k);
    }
    return 0;
  }

  Abc_Print(-2, "usage: lsv cut tt <k>\n");
  Abc_Print(-2, "\t       prints truth tables of k-feasible cuts\n");
  Abc_Print(-2, "usage: lsv cut bddsize <k>\n");
  Abc_Print(-2, "\t       prints ROBDD sizes of k-feasible cuts\n");
  return 1;
}

static bool Lsv_ParseInt(const char* s, int lo, int hi, int* pOut) {
  char* end = nullptr;
  long v = strtol(s, &end, 10);
  if (end == s || *end != '\0' || v < lo || v > hi) {
    return false;
  }
  *pOut = (int)v;
  return true;
}

static void Lsv_PrintIds(const std::vector<int>& ids) {
  for (size_t i = 0; i < ids.size(); i++) {
    printf(i ? " %d" : "%d", ids[i]);
  }
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  int fAll = 0;
  int fVerbose = 0;
  int c;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "avh")) != EOF) {
    switch (c) {
      case 'a':
        fAll ^= 1;
        break;
      case 'v':
        fVerbose ^= 1;
        break;
      default:
        goto usage;
    }
  }
  {
    if (argc - globalUtilOptind != 2) {
      goto usage;
    }
    int k = 0;
    int l = 0;
    // l <= 6 keeps the 2^l-bit masks in 64 bits; k <= 20 bounds the 2^k
    // leaf values per cut. The spec's tests use k <= 6 and l <= 4.
    if (!Lsv_ParseInt(argv[globalUtilOptind], 1, 20, &k) ||
        !Lsv_ParseInt(argv[globalUtilOptind + 1], 1, 6, &l)) {
      Abc_Print(-1, "k must be in [1, 20] and l in [1, 6].\n");
      return 1;
    }
    Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
    if (!pNtk) {
      Abc_Print(-1, "Empty network.\n");
      return 1;
    }
    if (!Abc_NtkIsStrash(pNtk)) {
      Abc_Print(-1, "Network is not structurally hashed. Run strash first.\n");
      return 1;
    }
    Lsv_KlStats stats;
    std::vector<Lsv_KlCut> cuts =
        Lsv_EnumerateKlCuts(pNtk, k, l, fAll, fVerbose ? &stats : nullptr);
    if (fVerbose) {
      printf("[kl] search: %lld candidates, %lld KL cuts, %zu printed, %.2f s\n",
             stats.nCandidates, stats.nValid, cuts.size(),
             stats.searchSeconds);
    }
    abctime clkFlex = Abc_Clock();
    std::vector<uint64_t> masks;
    for (const Lsv_KlCut& cut : cuts) {
      if (!Lsv_ComputeFlexibility(pNtk, cut, masks)) {
        Abc_Print(-1, "SAT solver failed on a KL cut.\n");
        return 1;
      }
      // Format from the spec: "<v_1> ... <v_m>: <u_1> ... <u_n>: <F_0> ..."
      Lsv_PrintIds(cut.roots);
      printf(": ");
      Lsv_PrintIds(cut.leaves);
      printf(":");
      for (uint64_t mask : masks) {
        printf(" %llX", (unsigned long long)mask);
      }
      if (fAll) {
        printf(" | size %d", cut.size);
      }
      printf("\n");
    }
    if (fVerbose) {
      printf("[kl] flexibility: %.2f s\n",
             1.0 * (Abc_Clock() - clkFlex) / CLOCKS_PER_SEC);
    }
    return 0;
  }

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-avh] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts (|U| <= k, |V| <= l)\n");
  Abc_Print(-2, "\t        and their flexibility\n");
  Abc_Print(-2, "\t-a    : print every KL cut with its size (debug)\n");
  Abc_Print(-2, "\t-v    : print timing and counters (debug)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
