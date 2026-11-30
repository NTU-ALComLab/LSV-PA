#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "lsvKlFlex.h"

#include <cerrno>
#include <climits>
#include <cstdlib>

static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv);

void init(Abc_Frame_t* pAbc) {
  Cmd_CommandAdd(pAbc, "LSV", "lsv_kl_flex", Lsv_CommandKlFlex, 0);
}

void destroy(Abc_Frame_t* pAbc) {}

Abc_FrameInitializer_t frame_initializer = {init, destroy};

struct PackageRegistrationManager {
  PackageRegistrationManager() { Abc_FrameAddInitializer(&frame_initializer); }
} lsvPackageRegistrationManager;

static bool Lsv_ParseBoundedInt(const char* text, int minimum, int maximum,
                                int& value) {
  char* end = nullptr;
  errno = 0;
  long parsed = std::strtol(text, &end, 10);
  if (errno == ERANGE || end == text || *end != '\0' || parsed < minimum ||
      parsed > maximum || parsed > INT_MAX)
    return false;
  value = static_cast<int>(parsed);
  return true;
}

static int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  int option, k, l;
  Extra_UtilGetoptReset();
  while ((option = Extra_UtilGetopt(argc, argv, "h")) != EOF) {
    switch (option) {
      case 'h':
      default:
        goto usage;
    }
  }
  if (globalUtilOptind + 2 != argc) goto usage;
  if (!Lsv_ParseBoundedInt(argv[globalUtilOptind], 2, 6, k) ||
      !Lsv_ParseBoundedInt(argv[globalUtilOptind + 1], 1, 4, l)) {
    Abc_Print(-1, "Expected integers with 2 <= k <= 6 and 1 <= l <= 4.\n");
    return 1;
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "The network is not an AIG (run \"strash\" first).\n");
    return 1;
  }
  if (!Abc_NtkIsComb(pNtk)) {
    Abc_Print(-1, "The network must be combinational.\n");
    return 1;
  }
  return Lsv_NtkKlFlex(pNtk, k, l);

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-h] <k> <l>\n");
  Abc_Print(-2, "\t        maximum KL cuts and their flexibility\n");
  Abc_Print(-2, "\t<k>   : maximum leaves (2 <= k <= 6)\n");
  Abc_Print(-2, "\t<l>   : maximum roots (1 <= l <= 4)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}

