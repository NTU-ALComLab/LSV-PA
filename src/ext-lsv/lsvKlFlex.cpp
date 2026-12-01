// PA2: lsv_kl_flex <k> <l>
//
// Finds the maximum KL cuts of a strashed AIG and prints the flexibility
// (Boolean relation) of each of them.
//
// Reformulation used throughout this file. For a KL cut (U, V) let
// S = V u I(U, V) be the nodes inside the cut, and let O(S) be the nodes of S
// that have a fanout outside S, drive a PO, or have no fanout at all.
//   * U = fanins(S) \ S, so U is determined by S.
//   * (K4) holds iff O(S) is a subset of V, and the size of the cut is |S|.
//   * Every node of S lies below some node of O(S), so S = cone(O(S), U).
// Conversely, every non-empty set S of AND nodes with |fanins(S) \ S| <= k,
// |O(S)| <= l whose leaves satisfy (K3) yields exactly the KL cuts (U, V) with
// O(S) <= V <= S and |V| <= l, all of size |S|. We therefore search for the
// largest such "windows" S (branch and bound) and expand each into its cuts.
//
// Flexibility. Forcing a root v that is not in O(S) is never observable: all
// fanouts of v are inside S, and every node of S that is seen from outside
// (O(S)) is forced as well. Hence A_V(u) = { c : c restricted to O(S) is in
// A_O(S)(u) }, and the flexibility is computed once per window, for
// V = O(S): simulation of shared patterns settles most questions, local
// windows prove some leaf values impossible, and SAT settles the rest (see
// the section "Flexibility" below).
//
// The windows are independent: when they take a while, worker processes
// (fork) share them and send their output to the parent through pipes.

#include "base/abc/abc.h"
#include "base/main/main.h"
#include "base/main/mainInt.h"
#include "sat/bsat/satSolver.h"
#include "sat/glucose/AbcGlucose.h"
#include "sat/glucose/SimpSolver.h"
#include "sat/cadical/ccadical.h"
#include "sat/kissat/kissat.h"

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#if defined(__unix__) || defined(__APPLE__)
#define KL_FORK 1  // windows may be processed by several worker processes
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#endif

namespace {

const int kMaxK = 6;  // maximum number of leaves supported (the spec has k <= 6)
const int kMaxL = 6;  // maximum number of roots supported (2^l <= 64)
const int kInf = INT_MAX;
const int kMaxProcs = 16;  // worker processes by default (see defaultProcs), at most this many
const std::chrono::milliseconds kSerialTime(200);  // exhaustive patterns: serial time before forking

// One worker per CPU up to 8 workers, one per two CPUs beyond 16 CPUs (a
// worker may run a second solver thread on a hard query), at most kMaxProcs,
// and at most one per 768 MB of memory (a worker with a hard query may use
// several hundred MB).
static int defaultProcs() {
#ifdef KL_FORK
  long ncpu = std::max(1L, sysconf(_SC_NPROCESSORS_ONLN));
  long n = std::min(std::max(std::min(ncpu, 8L), ncpu / 2), (long)kMaxProcs);
  long pages = sysconf(_SC_PHYS_PAGES), pageSize = sysconf(_SC_PAGESIZE);
  if (pages > 0 && pageSize > 0)
    n = std::min(n, (long)((double)pages * pageSize / (768.0 * 1024 * 1024)));
  return (int)std::max(1L, n);
#else
  return 1;
#endif
}

enum ObjType : char { T_NONE = 0, T_CONST, T_CI, T_AND, T_CO };

struct Cut {
  uint64_t sign;  // bit (id % 64) of every leaf, for fast filtering
  int n;
  int vol;        // number of AND nodes in the cone of the root over the cut
  int leaf[kMaxK];
};

static inline uint64_t idSign(int id) { return uint64_t(1) << (id & 63); }

// Sorted union of the leaves of a and b; false if it exceeds k leaves.
static bool mergeCuts(const Cut& a, const Cut& b, int k, Cut& m) {
  int i = 0, j = 0, n = 0;
  while (i < a.n || j < b.n) {
    if (n == k) return false;
    if (j == b.n || (i < a.n && a.leaf[i] < b.leaf[j]))
      m.leaf[n++] = a.leaf[i++];
    else if (i == a.n || b.leaf[j] < a.leaf[i])
      m.leaf[n++] = b.leaf[j++];
    else
      m.leaf[n++] = a.leaf[i++], j++;
  }
  m.n = n;
  return true;
}

// Is every leaf of a also a leaf of b?
static bool cutSubset(const Cut& a, const Cut& b) {
  if ((a.sign & ~b.sign) != 0 || a.n > b.n) return false;
  int j = 0;
  for (int i = 0; i < a.n; ++i) {
    while (j < b.n && b.leaf[j] < a.leaf[i]) ++j;
    if (j == b.n || b.leaf[j] != a.leaf[i]) return false;
  }
  return true;
}

// Thin interface over two of ABC's SAT solvers.
enum SatKind { SAT_GLUCOSE = 0, SAT_BSAT = 1 };
class Sat {
 public:
  explicit Sat(int kind) : kind_(kind) {
    if (kind_ == SAT_GLUCOSE) {
      gs_ = bmcg_sat_solver_start();
      bmcg_sat_solver_eliminate(gs_, 1);  // no variable elimination: cheaper clause addition
    } else {
      bs_ = sat_solver_new();
    }
  }
  ~Sat() {
    if (kind_ == SAT_GLUCOSE) bmcg_sat_solver_stop(gs_);
    else sat_solver_delete(bs_);
  }
  void setNumVars(int n) {
    if (kind_ == SAT_GLUCOSE) bmcg_sat_solver_set_nvars(gs_, n);
    else sat_solver_setnvars(bs_, n);
  }
  void addClause(int* lits, int n) {
    if (kind_ == SAT_GLUCOSE) bmcg_sat_solver_addclause(gs_, lits, n);
    else sat_solver_addclause(bs_, lits, lits + n);
  }
  // 1: satisfiable, -1: unsatisfiable, 0: undecided
  int solve(int* lits, int n) {
    if (kind_ == SAT_GLUCOSE) return bmcg_sat_solver_solve(gs_, lits, n);
    return sat_solver_solve(bs_, lits, lits + n, 0, 0, 0, 0);
  }
  // Excludes a variable that is no longer used from the decisions, or makes
  // it a decision variable again when it is reused.
  void retire(int v) {
    if (kind_ == SAT_GLUCOSE) ((Gluco::SimpSolver*)gs_)->setDecisionVar(v, false);
  }
  void activate(int v) {
    if (kind_ == SAT_GLUCOSE) ((Gluco::SimpSolver*)gs_)->setDecisionVar(v, true);
  }
  // Stops a running solve call (from another thread) when *p becomes nonzero.
  void setStop(int* p) {
    if (kind_ == SAT_GLUCOSE) bmcg_sat_solver_set_stop(gs_, p);
  }
  // Limits the CPU time of the following solve calls (0: no limit).
  void setTimeLimit(double sec) {
    abctime lim = sec > 0 ? Abc_Clock() + (abctime)(sec * CLOCKS_PER_SEC) : 0;
    if (kind_ == SAT_GLUCOSE) bmcg_sat_solver_set_runtime_limit(gs_, lim);
    else sat_solver_set_runtime_limit(bs_, lim);
  }
  int value(int v) {
    if (kind_ == SAT_GLUCOSE) return bmcg_sat_solver_read_cex_varvalue(gs_, v);
    return sat_solver_var_value(bs_, v);
  }
  // After an unsatisfiable solve call: the negations of the assumptions
  // that the refutation used (a subset of them).
  void finalConflict(std::vector<int>& lits) {
    int* a = nullptr;
    int k = kind_ == SAT_GLUCOSE ? bmcg_sat_solver_final(gs_, &a) : sat_solver_final(bs_, &a);
    lits.assign(a, a + k);
  }

 private:
  int kind_;
  sat_solver* bs_ = nullptr;
  bmcg_sat_solver* gs_ = nullptr;
};

struct Window {
  std::vector<int> S, L, R;  // nodes, leaves, outputs; each sorted by ID
};

class KlFlex {
 public:
  KlFlex(Abc_Ntk_t* pNtk, int k, int l);
  ~KlFlex();
  bool fVerbose = false;      // print statistics to stderr
  bool fAll = false;          // print every KL cut (with its size), for testing
  bool fNoExhaustive = false; // always use random simulation + SAT, for testing
  bool fCount = false;        // only count all KL cuts, for testing
  int satKind = SAT_GLUCOSE;  // SAT solver
  int nProcs = 0;             // worker processes (0: defaultProcs())
  int oneShotKind = 1;        // solver for hard queries: 0: none, 1: Kissat, 2: CaDiCaL, 3: both
  bool fStress = false;       // every query goes through the whole ladder, for testing
  void run();

 private:
  int k_, l_;

  // ---- network (indexed by object ID) ----
  int nObj_;
  int constId_ = -1;
  std::vector<char> type_;
  std::vector<int> fin0_, fin1_;
  std::vector<char> cmp0_, cmp1_;
  std::vector<int> foStart_, foList_;  // fanouts (CSR)
  std::vector<int> pos_;               // topological position of AND nodes
  std::vector<int> order_;             // AND nodes in topological order
  std::vector<int> dPi_;               // distance to the closest CI
  std::vector<int> cis_, cos_;

  int nFanouts(int id) const { return foStart_[id + 1] - foStart_[id]; }
  int posOf(int id) const { return type_[id] == T_AND ? pos_[id] : kInf; }

  // ---- cuts, indexed by topological position ----
  std::vector<int> cutStart_;
  std::vector<Cut> cuts_;
  std::vector<int> maxVolUpTo_;   // max cut volume over positions <= p
  std::vector<int> maxVolBelow_;  // max cut volume over positions < p
  std::vector<int> maxVolAt_;     // max cut volume at position p
  std::vector<int> cutPos_;       // position of the root of each cut
  std::vector<int> leafStart_, leafCuts_;  // cuts containing each node
  std::vector<int> sizeStart_, sizeCuts_;  // cuts of each size
  std::vector<int> leafVolSuf_;  // suffix max of volumes along leafCuts_
  std::vector<int> volBySize_;   // [s * N + p]: max volume, <= s leaves, pos < p
  int leafVolBelow(int x, int p) const;

  // ---- traversal marks ----
  std::vector<unsigned> mark_;
  unsigned stamp_ = 0;

  // ---- search state ----
  std::vector<char> inS_, inL_;
  std::vector<int> extCnt_;  // for nodes in S: number of fanouts outside S
  std::vector<int> sNodes_, lNodes_, tops_;
  uint64_t sigL_ = 0;
  int numOut_ = 0;
  int best_ = 0;
  // Windows of the current best size, stored flat: S, L and R of window i
  // are consecutive in winData_ starting at wins_[i].at.
  struct WinRef { size_t at; int nS, nL, nR; };
  std::vector<int> winData_;
  std::vector<WinRef> wins_;
  Window loadWindow(const WinRef& r) const;
  std::string out_;  // output buffer
  void flushOut();
  // Worker processes: a worker sends the output of each window to the parent
  // through a pipe, as records (window index, length, final flag, text).
  int outFd_ = -1;      // in a worker: the write end of its pipe
  size_t curWin_ = 0;   // window being processed
  void processWindow(size_t i);
  void sendRecord(bool final);
  bool runParallel(size_t first, int nProcs);
  std::vector<std::vector<int>> newBuf_;
  std::vector<int> stackBuf_;
  long long nSearch_ = 0, nWin_ = 0, nKl_ = 0;

  void buildNetwork(Abc_Ntk_t* pNtk);
  void computeCuts();
  void buildIndexes();
  bool collectCone(int root, const Cut& c, std::vector<int>& fresh);
  bool leavesIrredundant();
  bool reachesCiAvoidingLeaves(int u);
  void prepass();
  void apply(int t, const Cut& c, const std::vector<int>& fresh);
  void undo(const std::vector<int>& fresh, uint64_t oldSig, size_t oldL);
  void evaluate();
  void extend();

  // ---- flexibility: patterns shared by all windows ----
  // The value of every node, node-major ([id * gWmax_ + w] for w < gW_). The
  // first gFixedW_ words are random, or enumerate all CI values when there
  // are few CIs (then gExact_ and no SAT is needed); the others form a pool
  // of SAT witnesses collected along the way (poolWords_ words, reused
  // circularly).
  int poolWords_ = 64;
  int gW_ = 0, gWmax_ = 0, gFixedW_ = 0, gNextPool_ = 0;
  bool gExact_ = false;
  std::vector<uint64_t> gsim_;
  std::vector<uint64_t> pendCi_;  // CI values of pending witnesses, bit q = witness q
  int nPend_ = 0;
  uint64_t poolSeed_ = 0x2545F4914F6CDD1Dull;
  void globalSimInit();
  void simulateColumns(int w0, int w1);
  void addWitness();
  void flushWitnesses();

  // ---- flexibility: forcing simulation ----
  static const int kChunk = 8;   // pattern words per forcing simulation
  std::vector<int> rj_;          // root index of a node of R, else -1
  std::vector<uint64_t> dval_;   // [id * kChunk + i]: difference of node id
  std::vector<unsigned> dmark_;  // node has a difference when == dstamp_
  std::vector<uint64_t> pend_;   // bitset of pending topological positions
  unsigned dstamp_ = 0;
  std::vector<uint64_t> umask_, umask2_;  // patterns of each leaf value
  template <class Base>
  void forceSim(const std::vector<int>& R, int c, int W, const Base& base,
                const uint64_t* rootMask, uint64_t* out);
  void witnessExclusions(const Window& win, int u, std::vector<uint64_t>& excl);
  // Deep simulation of a hard observability query: random patterns in
  // blocks of kChunk words, until a witness is found or the time is over.
  std::vector<uint64_t> dsim_;
  uint64_t deepSeed_ = 0x853C49E6748FEA9Bull;
  long long nDeepFound_ = 0, nDeepTry_ = 0, nDeepLongFound_ = 0, nDeepLongTry_ = 0;
  bool deepSim(const Window& win, int u, int c, int freeMask, double seconds);
  // The CI values of the last kRecent witnesses: deep simulation also tries
  // mutations of them (nearby windows tend to be sensitized by similar inputs).
  static const int kRecent = 32;
  std::vector<char> recent_;
  long long nRecent_ = 0;
  std::vector<int> leafCis_, coneCis_;  // CIs below the leaves / in the cone
  void mutantWord(const Window& win, std::vector<char>& produced, std::vector<int>& rootVal,
                  std::vector<uint64_t>& excl);

  // ---- flexibility: local proofs of unproducible leaf values ----
  std::vector<uint64_t> lval_;
  std::vector<char> impossible_;

  // ---- flexibility: facts proven by SAT, shared by all windows ----
  // A fact (literals: node * 2 + value) is either
  //   SDC: the literals lits cannot hold together, or
  //   ODC: whenever lits hold, forcing the nodes of `force` to their values
  //        and the nodes of `freeR` to any values is not observable.
  // Facts are appended to a region of shared memory (records of ints:
  // length, kind, |lits|, |force|, |freeR| and the three lists), so that
  // worker processes see each other's facts; each process reads the new
  // records into a local index (by the node of the first literal of lits for
  // SDC, of force for ODC).
  struct Fact {
    char kind;  // 0: SDC, 1: ODC
    std::vector<int> lits, force, freeR;
  };
  // Running solver threads of all processes (shared), and the CPUs: a hard
  // query runs a second solver on a thread unless there are already 1.5
  // threads per CPU.
  long* busy_ = nullptr;
  long nCpu_ = 1;
  int* factMem_ = nullptr;  // [0..1]: ints in use (int64); records from index 2
  long long factCap_ = 0, factPos_ = 2;
  std::vector<Fact> facts_;
  std::vector<std::vector<int>> factsByNode_;
  std::vector<int> factsNoForce_;  // ODC facts with an empty force list
  std::vector<int> sdcFacts_;      // SDC facts, in the order read
  size_t sdcInShared_ = 0;         // SDC facts already in the shared solver
  int osRootFree_ = 0;             // one-shot: roots left free (bit m - 1 - j for root j)
  void addFactClauses(bool shared);
  long long nFactsAdded_ = 0, nFactHits_ = 0;
  void initFacts();
  void addFact(char kind, std::vector<int> lits, std::vector<int> force, std::vector<int> freeR);
  void syncFacts();
  std::vector<char> localReachable(const std::vector<int>& L, int maxIn);

  // ---- flexibility: SAT ----
  // sat_ is either the solver of a single window (varC_ maps the nodes of
  // its cone) or the solver shared by consecutive overlapping windows with
  // large cones (sharedLive_; varC_ maps all nodes).
  std::unique_ptr<Sat> sat_;
  std::vector<int> varC_, cvar_, dvar_;  // node -> variable in C, in C', difference
  int satVars_ = 0, satLimit_ = 0;
  std::vector<int> freeVars_, winVars_;  // shared solver: reusable / in use
  bool sharedLive_ = false;
  std::vector<int> prevS_;  // nodes of the previous window that used SAT
  std::vector<int> tfo_, drivers_, cone_;
  // Hard queries: a one-shot solver on a CNF with the query as unit clauses.
  std::vector<int> osVar_, osVar2_;  // node -> variable in C / C' of the one-shot CNF
  std::vector<int> osCis_;           // CIs of the one-shot CNF
  std::vector<char> osVal_;          // their values in its model
  std::vector<int> osCnf_;
  int oneShot(const Window& win, int u, int c, int freeMask, std::vector<int>* incAs);
  long long nOneShot_ = 0, nOneShotWins_[2] = {0, 0};
  void buildSharedSolver();
  void satPhase(const Window& win, std::vector<char>& produced,
                std::vector<int>& rootVal, std::vector<uint64_t>& excl);
  void logSlow(const char* what, int res, std::chrono::steady_clock::time_point since);
  const char* lastBy_ = "";  // which step answered the last query (verbose)

  std::vector<uint64_t> computeFlex(const Window& w);
  void printWindow(const Window& w, const std::vector<uint64_t>& maskR);

  // ---- statistics (-v, -n) ----
  long long nSat_ = 0, nSatWin_ = 0, nSatBuild_ = 0, coneSum_ = 0;
  long long nLocalProved_ = 0, nProdSat_ = 0, nObsSat_ = 0, nObsCalls_ = 0, nMutantWords_ = 0;
};

KlFlex::KlFlex(Abc_Ntk_t* pNtk, int k, int l) : k_(k), l_(l) {
  buildNetwork(pNtk);
}

KlFlex::~KlFlex() {
#ifdef KL_FORK
  if (factMem_) munmap(factMem_, (size_t)factCap_ * sizeof(int));
  if (busy_) munmap(busy_, 64);
#endif
}

void KlFlex::buildNetwork(Abc_Ntk_t* pNtk) {
  nObj_ = Abc_NtkObjNumMax(pNtk);
  type_.assign(nObj_, T_NONE);
  fin0_.assign(nObj_, -1);
  fin1_.assign(nObj_, -1);
  cmp0_.assign(nObj_, 0);
  cmp1_.assign(nObj_, 0);
  pos_.assign(nObj_, -1);
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachObj(pNtk, pObj, i) {
    int id = Abc_ObjId(pObj);
    if (pObj == Abc_AigConst1(pNtk)) {
      type_[id] = T_CONST;
      constId_ = id;
    } else if (Abc_ObjIsCi(pObj)) {
      type_[id] = T_CI;
      cis_.push_back(id);
    } else if (Abc_ObjIsCo(pObj)) {
      type_[id] = T_CO;
      fin0_[id] = Abc_ObjFaninId0(pObj);
      cmp0_[id] = Abc_ObjFaninC0(pObj);
      cos_.push_back(id);
    } else if (Abc_ObjIsNode(pObj)) {
      type_[id] = T_AND;
      fin0_[id] = Abc_ObjFaninId0(pObj);
      fin1_[id] = Abc_ObjFaninId1(pObj);
      cmp0_[id] = Abc_ObjFaninC0(pObj);
      cmp1_[id] = Abc_ObjFaninC1(pObj);
    }
  }
  // Fanouts.
  foStart_.assign(nObj_ + 1, 0);
  for (int id = 0; id < nObj_; ++id) {
    if (type_[id] == T_AND) {
      foStart_[fin0_[id] + 1]++;
      foStart_[fin1_[id] + 1]++;
    } else if (type_[id] == T_CO) {
      foStart_[fin0_[id] + 1]++;
    }
  }
  for (int id = 0; id < nObj_; ++id) foStart_[id + 1] += foStart_[id];
  foList_.assign(foStart_[nObj_], 0);
  std::vector<int> fill(foStart_.begin(), foStart_.end() - 1);
  for (int id = 0; id < nObj_; ++id) {
    if (type_[id] == T_AND) {
      foList_[fill[fin0_[id]]++] = id;
      foList_[fill[fin1_[id]]++] = id;
    } else if (type_[id] == T_CO) {
      foList_[fill[fin0_[id]]++] = id;
    }
  }
  // Topological order of all AND nodes (iterative DFS on fanins).
  std::vector<char> state(nObj_, 0);
  std::vector<int> st;
  for (int root = 0; root < nObj_; ++root) {
    if (type_[root] != T_AND || state[root]) continue;
    st.push_back(root);
    while (!st.empty()) {
      int v = st.back();
      if (state[v] == 0) {
        state[v] = 1;
        if (type_[fin0_[v]] == T_AND && !state[fin0_[v]]) st.push_back(fin0_[v]);
        if (type_[fin1_[v]] == T_AND && !state[fin1_[v]]) st.push_back(fin1_[v]);
      } else {
        st.pop_back();
        if (state[v] == 1) {
          state[v] = 2;
          pos_[v] = (int)order_.size();
          order_.push_back(v);
        }
      }
    }
  }
  dPi_.assign(nObj_, kInf);
  for (int id : cis_) dPi_[id] = 0;
  for (int id : order_) {
    int d = std::min(dPi_[fin0_[id]], dPi_[fin1_[id]]);
    dPi_[id] = d == kInf ? kInf : d + 1;
  }
  mark_.assign(nObj_, 0);
  inS_.assign(nObj_, 0);
  inL_.assign(nObj_, 0);
  extCnt_.assign(nObj_, 0);
  rj_.assign(nObj_, -1);
  cvar_.assign(nObj_, -1);
  dvar_.assign(nObj_, -1);
  varC_.assign(nObj_, -1);
  dval_.assign((size_t)nObj_ * kChunk, 0);
  dmark_.assign(nObj_, 0);
  pend_.assign(order_.size() / 64 + 1, 0);
}

// ---------------------------------------------------------------------------
// Cut enumeration: all irredundant k-feasible cuts (a cut is dropped when
// another cut of the same node is a subset of it). The roots of a valid window
// reach their leaves through irredundant cuts only (see leavesIrredundant).
// ---------------------------------------------------------------------------
void KlFlex::computeCuts() {
  // The cuts of every AND node are appended to cuts_ in topological order;
  // a node's list also includes its trivial cut implicitly (index 0 below).
  cutStart_.assign(order_.size() + 1, 0);
  cuts_.clear();
  auto numCuts = [&](int f) {
    return type_[f] == T_AND ? 1 + cutStart_[pos_[f] + 1] - cutStart_[pos_[f]] : 1;
  };
  auto getCut = [&](int f, int i, Cut& c) {
    if (i > 0) {
      c = cuts_[cutStart_[pos_[f]] + i - 1];
    } else if (type_[f] == T_CONST) {
      c.sign = 0, c.n = 0, c.vol = 0;
    } else {
      c.sign = idSign(f), c.n = 1, c.vol = 0, c.leaf[0] = f;
    }
  };
  Cut a, b, m;
  for (size_t p = 0; p < order_.size(); ++p) {
    int id = order_[p];
    size_t start = cuts_.size();
    cutStart_[p] = (int)start;
    int f0 = fin0_[id], f1 = fin1_[id];
    int n0 = numCuts(f0), n1 = numCuts(f1);
    for (int i = 0; i < n0; ++i) {
      getCut(f0, i, a);
      for (int j = 0; j < n1; ++j) {
        getCut(f1, j, b);
        m.sign = a.sign | b.sign;
        if (__builtin_popcountll(m.sign) > k_) continue;
        if (!mergeCuts(a, b, k_, m)) continue;
        bool skip = false, dominates = false;
        for (size_t q = start; q < cuts_.size(); ++q) {
          if (cutSubset(cuts_[q], m)) {
            skip = true;
            break;
          }
          if (!dominates && cutSubset(m, cuts_[q])) dominates = true;
        }
        if (skip) continue;
        if (dominates) {
          size_t w = start;
          for (size_t q = start; q < cuts_.size(); ++q)
            if (!cutSubset(m, cuts_[q])) cuts_[w++] = cuts_[q];
          cuts_.resize(w);
        }
        m.vol = 0;
        cuts_.push_back(m);
      }
    }
  }
  cutStart_[order_.size()] = (int)cuts_.size();
  cuts_.shrink_to_fit();
}

// Collects the cone of `root` over cut `c` (the nodes reached from root
// without passing through a leaf of c). The nodes not yet in S go to `fresh`.
// Fails if the cone contains a current leaf (the cut would not be compatible
// with the current window) or reaches a CI (c is not a cut).
bool KlFlex::collectCone(int root, const Cut& c, std::vector<int>& fresh) {
  unsigned leafMark = ++stamp_, seen = ++stamp_;
  for (int i = 0; i < c.n; ++i) mark_[c.leaf[i]] = leafMark;
  fresh.clear();
  std::vector<int>& st = stackBuf_;
  st.clear();
  st.push_back(root);
  while (!st.empty()) {
    int w = st.back();
    st.pop_back();
    if (mark_[w] == leafMark || mark_[w] == seen) continue;
    mark_[w] = seen;
    if (type_[w] == T_CONST) continue;
    if (type_[w] != T_AND || inL_[w]) return false;
    if (!inS_[w]) fresh.push_back(w);
    st.push_back(fin0_[w]);
    st.push_back(fin1_[w]);
  }
  return true;
}

// (K3): does leaf u have a path to a CI that avoids the other leaves?
bool KlFlex::reachesCiAvoidingLeaves(int u) {
  if (type_[u] == T_CI) return true;
  unsigned seen = ++stamp_;
  std::vector<int>& st = stackBuf_;
  st.clear();
  // Explore the fanin closer to a CI first.
  auto pushFanins = [&](int w) {
    int a = fin0_[w], b = fin1_[w];
    if (dPi_[a] < dPi_[b]) std::swap(a, b);
    st.push_back(a);
    st.push_back(b);
  };
  pushFanins(u);
  while (!st.empty()) {
    int w = st.back();
    st.pop_back();
    if (mark_[w] == seen) continue;
    mark_[w] = seen;
    if (inL_[w] || type_[w] == T_CONST) continue;
    if (type_[w] == T_CI) return true;
    pushFanins(w);
  }
  return false;
}

bool KlFlex::leavesIrredundant() {
  for (int u : lNodes_)
    if (!reachesCiAvoidingLeaves(u)) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Window search.
//
// A window S is generated from its tops (nodes of S without fanout in S),
// taken in decreasing topological position, each with the cut formed by the
// leaves it reaches. In a valid window these cuts are irredundant: if a leaf
// u reached first from top t were redundant for t, every path from u to a CI
// would hit another leaf, violating (K3). Adding top t with cut c to the
// current window keeps it consistent iff no leaf of c is in S and no current
// leaf lies strictly inside cone(t, c); then S and the leaf set only grow,
// and every valid window is generated exactly once.
//
// Pruning:
//  * at most k leaves and at most l tops (every top is an output);
//  * a node of S with an external fanout at a position above the next top can
//    never lose that fanout, so it stays an output: at most l - 1 of them may
//    exist when the next top is added;
//  * branch and bound on |S| with the volumes of the cuts.
// ---------------------------------------------------------------------------
void KlFlex::apply(int t, const Cut& c, const std::vector<int>& fresh) {
  for (int x : fresh) {
    inS_[x] = 1;
    sNodes_.push_back(x);
    int fo = nFanouts(x);
    extCnt_[x] = fo > 0 ? fo : 1;  // a node without fanout is an output
    numOut_++;
  }
  for (int x : fresh) {
    int f[2] = {fin0_[x], fin1_[x]};
    for (int y : f)
      if (type_[y] == T_AND && inS_[y] && --extCnt_[y] == 0) numOut_--;
  }
  for (int i = 0; i < c.n; ++i) {
    int u = c.leaf[i];
    if (!inL_[u]) {
      inL_[u] = 1;
      lNodes_.push_back(u);
    }
  }
  sigL_ |= c.sign;
  tops_.push_back(t);
}

void KlFlex::undo(const std::vector<int>& fresh, uint64_t oldSig, size_t oldL) {
  tops_.pop_back();
  sigL_ = oldSig;
  while (lNodes_.size() > oldL) {
    inL_[lNodes_.back()] = 0;
    lNodes_.pop_back();
  }
  for (int x : fresh) {
    int f[2] = {fin0_[x], fin1_[x]};
    for (int y : f)
      if (type_[y] == T_AND && inS_[y] && extCnt_[y]++ == 0) numOut_++;
  }
  for (int x : fresh) {
    inS_[x] = 0;
    numOut_--;
  }
  sNodes_.resize(sNodes_.size() - fresh.size());
}

void KlFlex::evaluate() {
  ++nSearch_;
  if (numOut_ > l_) return;
  int sz = (int)sNodes_.size();
  if (sz < best_) return;
  if (!leavesIrredundant()) return;
  if (fCount) {  // count the KL cuts O(S) <= V <= S, |V| <= l
    int e = sz - numOut_, room = l_ - numOut_;
    long long binom = 1;
    for (int j = 0; j <= room && j <= e; ++j) {
      nKl_ += binom;
      binom = binom * (e - j) / (j + 1);
    }
    ++nWin_;
    return;
  }
  if (!fAll && sz > best_) {
    best_ = sz;
    winData_.clear();
    wins_.clear();
  }
  WinRef r;
  r.at = winData_.size();
  r.nS = sz;
  r.nL = (int)lNodes_.size();
  r.nR = numOut_;
  winData_.insert(winData_.end(), sNodes_.begin(), sNodes_.end());
  winData_.insert(winData_.end(), lNodes_.begin(), lNodes_.end());
  for (int x : sNodes_)
    if (extCnt_[x] > 0) winData_.push_back(x);
  int* base = winData_.data() + r.at;
  std::sort(base, base + r.nS);
  std::sort(base + r.nS, base + r.nS + r.nL);
  std::sort(base + r.nS + r.nL, base + r.nS + r.nL + r.nR);
  wins_.push_back(r);
}

void KlFlex::extend() {
  int depth = (int)tops_.size();
  int r = l_ - depth;  // tops that may still be added
  if (r <= 0) return;
  int hi = depth == 0 ? (int)order_.size() - 1 : pos_[tops_.back()] - 1;
  int lo = 0;
  if (depth > 0) {
    // Largest external-fanout position of every current output.
    std::vector<int> ev;
    for (int x : sNodes_) {
      if (extCnt_[x] == 0) continue;
      int e = nFanouts(x) == 0 ? kInf : -1;
      for (int i = foStart_[x]; i < foStart_[x + 1]; ++i) {
        int f = foList_[i];
        if (type_[f] == T_AND && inS_[f]) continue;
        e = std::max(e, posOf(f));
      }
      ev.push_back(e);
    }
    if ((int)ev.size() >= l_) {
      std::nth_element(ev.begin(), ev.begin() + (l_ - 1), ev.end(),
                       std::greater<int>());
      if (ev[l_ - 1] == kInf) return;
      lo = ev[l_ - 1];
    }
  }
  int sz = (int)sNodes_.size();
  int nL = (int)lNodes_.size();
  // Branch and bound: the bound below is non-increasing as the position of
  // the next top decreases, so it gives a lower limit on that position.
  {
    int a = lo, b = hi + 1;  // first p in [lo, hi] whose bound reaches best_
    while (a < b) {
      int mid = a + (b - a) / 2;
      if (sz + maxVolUpTo_[mid] + (r - 1) * maxVolBelow_[mid] < best_) a = mid + 1;
      else b = mid;
    }
    lo = a;
  }
  if (lo > hi) return;
  if (depth > 0) {  // the same bound for all the tops still to come (below hi + 1)
    int p = hi + 1;
    int nb = volBySize_[(size_t)(k_ - nL) * order_.size() + p];
    for (int li = 0; li < nL; ++li) nb = std::max(nb, leafVolBelow(lNodes_[li], p));
    if (sz + r * nb < best_) return;
  }

  std::vector<int>& fresh = newBuf_[depth];  // sized l + 1 in run()
  auto tryCut = [&](int ci) {
    int p = cutPos_[ci];
    int t = order_[p];
    if (inS_[t] || inL_[t]) return;
    const Cut& c = cuts_[ci];
    if (sz + c.vol + (r - 1) * maxVolBelow_[p] < best_) return;
    if (__builtin_popcountll(sigL_ | c.sign) > k_) return;
    int add = 0;
    for (int i = 0; i < c.n; ++i) {
      if (inS_[c.leaf[i]]) return;
      add += !inL_[c.leaf[i]];
    }
    if (nL + add > k_) return;
    if (r >= 2) {
      // Every later top (all below t) has a cut that either shares a leaf
      // with the window after adding c, or is disjoint from it and then fits
      // into the remaining leaf budget. This bounds the volume of each one.
      int nb = volBySize_[(size_t)(k_ - nL - add) * order_.size() + p];
      for (int li = 0; li < nL; ++li) nb = std::max(nb, leafVolBelow(lNodes_[li], p));
      for (int i = 0; i < c.n; ++i)
        if (!inL_[c.leaf[i]]) nb = std::max(nb, leafVolBelow(c.leaf[i], p));
      if (sz + c.vol + (r - 1) * nb < best_) return;
    }
    if (!collectCone(t, c, fresh)) return;
    uint64_t oldSig = sigL_;
    apply(t, c, fresh);
    evaluate();
    extend();
    undo(fresh, oldSig, (size_t)nL);
  };
  // Candidates, in decreasing position (cut indices grow with the position):
  //  (A) cuts sharing a leaf with the window, from the list of the first of
  //      their leaves that is in the window (so each is visited once);
  //  (B) cuts disjoint from the leaves that fit into the remaining budget.
  // When the position range holds fewer cuts than these lists, scan it.
  int ciLo = cutStart_[lo], ciHi = cutStart_[hi + 1];  // range [ciLo, ciHi)
  long long listWork = 0;
  for (int li = 0; li < nL; ++li)
    listWork += leafStart_[lNodes_[li] + 1] - leafStart_[lNodes_[li]];
  for (int s = 1; s <= k_ - nL; ++s) listWork += sizeStart_[s + 1] - sizeStart_[s];
  if (ciHi - ciLo <= listWork) {
    for (int p = hi; p >= lo; --p) {
      if (sz + maxVolAt_[p] + (r - 1) * maxVolBelow_[p] < best_) continue;
      for (int ci = cutStart_[p + 1] - 1; ci >= cutStart_[p]; --ci) tryCut(ci);
    }
    return;
  }
  struct Run {
    const int* cur;
    const int* end;
    int leaf;  // -1 for a size list
  };
  Run runs[2 * kMaxK + 2];
  int nRuns = 0;
  auto addRun = [&](const int* b, const int* e, int leaf) {
    // Lists are sorted by decreasing cut index; skip to the first one < ciHi.
    b = std::partition_point(b, e, [&](int ci) { return ci >= ciHi; });
    if (b != e && *b >= ciLo) runs[nRuns++] = {b, e, leaf};
  };
  for (int li = 0; li < nL; ++li) {
    int x = lNodes_[li];
    addRun(leafCuts_.data() + leafStart_[x], leafCuts_.data() + leafStart_[x + 1], x);
  }
  for (int s = 1; s <= k_ - nL; ++s)
    addRun(sizeCuts_.data() + sizeStart_[s], sizeCuts_.data() + sizeStart_[s + 1], -1);
  while (nRuns > 0) {
    int bestRun = 0;
    for (int i = 1; i < nRuns; ++i)
      if (*runs[i].cur > *runs[bestRun].cur) bestRun = i;
    Run& run = runs[bestRun];
    int ci = *run.cur;
    int leaf = run.leaf;
    if (++run.cur == run.end || *run.cur < ciLo) runs[bestRun] = runs[--nRuns];
    const Cut& c = cuts_[ci];
    int first = -1;
    for (int i = 0; i < c.n && first < 0; ++i)
      if (inL_[c.leaf[i]]) first = c.leaf[i];
    if (first == leaf) tryCut(ci);  // size lists: only cuts without leaves in L
  }
}

// Index of the cuts by leaf and by size, each sorted by decreasing position.
void KlFlex::buildIndexes() {
  int nc = (int)cuts_.size();
  cutPos_.assign(nc, 0);
  for (size_t p = 0; p < order_.size(); ++p)
    for (int ci = cutStart_[p]; ci < cutStart_[p + 1]; ++ci) cutPos_[ci] = (int)p;
  leafStart_.assign(nObj_ + 1, 0);
  sizeStart_.assign(kMaxK + 2, 0);
  for (const Cut& c : cuts_) {
    for (int i = 0; i < c.n; ++i) leafStart_[c.leaf[i] + 1]++;
    sizeStart_[c.n + 1]++;
  }
  for (int i = 0; i < nObj_; ++i) leafStart_[i + 1] += leafStart_[i];
  for (int s = 0; s <= kMaxK; ++s) sizeStart_[s + 1] += sizeStart_[s];
  leafCuts_.assign(leafStart_[nObj_], 0);
  sizeCuts_.assign(nc, 0);
  std::vector<int> fl(leafStart_.begin(), leafStart_.end() - 1);
  std::vector<int> fs(sizeStart_.begin(), sizeStart_.end() - 1);
  for (int ci = nc - 1; ci >= 0; --ci) {  // decreasing position
    const Cut& c = cuts_[ci];
    for (int i = 0; i < c.n; ++i) leafCuts_[fl[c.leaf[i]]++] = ci;
    sizeCuts_[fs[c.n]++] = ci;
  }
  // Volume bounds: suffix maxima along each leaf list (lower positions), and
  // the maximum volume of the cuts with at most s leaves below each position.
  leafVolSuf_.assign(leafCuts_.size(), 0);
  for (int x = 0; x < nObj_; ++x) {
    int m = 0;
    for (int i = leafStart_[x + 1] - 1; i >= leafStart_[x]; --i) {
      m = std::max(m, cuts_[leafCuts_[i]].vol);
      leafVolSuf_[i] = m;
    }
  }
  size_t N = order_.size();
  volBySize_.assign((size_t)(k_ + 1) * N, 0);
  for (int s = 1; s <= k_; ++s) {
    int m = 0;
    for (size_t p = 0; p < N; ++p) {
      volBySize_[s * N + p] = m;
      for (int ci = cutStart_[p]; ci < cutStart_[p + 1]; ++ci)
        if (cuts_[ci].n <= s) m = std::max(m, cuts_[ci].vol);
    }
  }
}

// Maximum volume of the cuts that contain node x and are rooted below p.
int KlFlex::leafVolBelow(int x, int p) const {
  const int* b = leafCuts_.data() + leafStart_[x];
  const int* e = leafCuts_.data() + leafStart_[x + 1];
  const int* it = std::partition_point(b, e, [&](int ci) { return cutPos_[ci] >= p; });
  return it == e ? 0 : leafVolSuf_[it - leafCuts_.data()];
}

// Volumes of all cuts, and a first lower bound on the maximum window size
// from single-top windows.
void KlFlex::prepass() {
  std::vector<int> cone;
  for (size_t p = 0; p < order_.size(); ++p) {
    int t = order_[p];
    for (int ci = cutStart_[p]; ci < cutStart_[p + 1]; ++ci) {
      Cut& c = cuts_[ci];
      collectCone(t, c, cone);
      c.vol = (int)cone.size();
      if (fAll || c.vol < best_) continue;
      // Single-top window cone(t, c): count its outputs.
      unsigned in = mark_[t];  // collectCone marked the cone with this stamp
      int nOut = 0;
      for (int x : cone) {
        bool out = nFanouts(x) == 0;
        for (int i = foStart_[x]; i < foStart_[x + 1] && !out; ++i) {
          int f = foList_[i];
          if (type_[f] != T_AND || mark_[f] != in) out = true;
        }
        nOut += out;
      }
      if (nOut > l_) continue;
      for (int i = 0; i < c.n; ++i) inL_[c.leaf[i]] = 1;
      bool ok = true;
      for (int i = 0; i < c.n && ok; ++i) ok = reachesCiAvoidingLeaves(c.leaf[i]);
      for (int i = 0; i < c.n; ++i) inL_[c.leaf[i]] = 0;
      if (ok) best_ = c.vol;
    }
  }
  size_t N = order_.size();
  maxVolUpTo_.assign(N, 0);
  maxVolBelow_.assign(N, 0);
  maxVolAt_.assign(N, 0);
  int run = 0;
  for (size_t p = 0; p < N; ++p) {
    maxVolBelow_[p] = run;
    for (int ci = cutStart_[p]; ci < cutStart_[p + 1]; ++ci)
      maxVolAt_[p] = std::max(maxVolAt_[p], cuts_[ci].vol);
    run = std::max(run, maxVolAt_[p]);
    maxVolUpTo_[p] = run;
  }
}

// ---------------------------------------------------------------------------
// Flexibility of a window for V = R (its outputs) and U = L (its leaves).
//
// 1. Simulation. All windows share one set of patterns: the values of every
//    node for random CI assignments, uniform and then with skewed densities
//    of ones (for all CI assignments when there are few CIs, which makes the
//    result exact), plus the SAT witnesses collected along the way. For a window, the
//    patterns are grouped by their leaf value u. For every forcing c of the
//    roots, the difference is propagated event-driven through the TFO of R,
//    in batches of words, only for patterns whose u is still undecided for c,
//    until none is left. A pattern with leaf value u shows that u is
//    produced; if its difference reaches a PO, c is not allowed for u.
// 2. Local proofs. A leaf value never reached when all input values of a
//    small window below the leaves are enumerated cannot be produced.
// 3. SAT, one query per open question, with assumptions:
//      * "is u produced?"              (U = u),
//      * "is forcing c observable?"    (U = u, p = c, mu = 1).
//    Open leaf values that differ only in some leaves are asked together, as
//    a cube without these leaves, and leaves (and roots) whose assumption a
//    refutation did not use are dropped as well, so that one proof can
//    settle several questions.
//    The solver holds copy C (the TFI of the affected PO drivers, the leaves
//    and the roots) and, once a forcing is open, the forced copy C' of the
//    TFO of R with D-chain clauses. A window whose cone covers most of the
//    network reuses the solver of the previous window if they overlap, with
//    its own clauses guarded by an activation literal that is disabled
//    afterwards, so that learned clauses carry over. Each satisfying
//    assignment is simulated to settle more pairs and kept as a pattern;
//    one that was expensive to find is also simulated with 63 neighbours
//    (one CI flipped), which often settle the window's other hard questions.
// 4. Hard queries (see satPhase): a query that the solver does not answer
//    quickly goes to deep simulation (many more random patterns and
//    mutations of recent witnesses, for observability: rare witnesses), and
//    then to the solver again, in parallel with Kissat on a one-shot CNF in
//    which the query is given as unit clauses.
// ---------------------------------------------------------------------------
static inline uint64_t xorshift(uint64_t& s) {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}

void KlFlex::globalSimInit() {
  int nCi = (int)cis_.size();
  size_t N = nObj_;
  if (!fNoExhaustive && nCi <= 16 &&
      (N << std::max(0, nCi - 6)) <= (size_t(1) << 24)) {
    gExact_ = true;  // the patterns enumerate all CI values
    gFixedW_ = nCi <= 6 ? 1 : 1 << (nCi - 6);
    gWmax_ = gFixedW_;
  } else {
    gExact_ = false;
    // 64 uniform words, then up to 64 biased ones, then a pool of 64 to 256
    // words; large networks get fewer biased and pool words, to keep about
    // 2^24 words in total.
    size_t budget = (size_t(1) << 24) / N;  // words per node
    size_t rest = budget > 64 + 64 ? budget - 64 - 64 : 0;
    size_t biased = std::min<size_t>(64, rest / 8 * 8);
    poolWords_ = 64 + (int)std::min<size_t>(192, rest - biased);
    gFixedW_ = 64 + (int)biased;
    gWmax_ = gFixedW_ + poolWords_;
  }
  gsim_.assign(N * gWmax_, 0);
  const uint64_t tt[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull,
                          0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull,
                          0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  uint64_t seed = 0x9E3779B97F4A7C15ull;
  // The words after the first 64 use skewed densities of ones (1/4, 3/4,
  // 1/8, 7/8, 1/16, 15/16): such inputs reach the extreme values that
  // sensitize long carry and comparison chains in arithmetic logic, which
  // uniform patterns rarely do. Being simulated last, they are only used for
  // the questions the uniform words leave open.
  for (int i = 0; i < nCi; ++i) {
    uint64_t* v = &gsim_[(size_t)cis_[i] * gWmax_];
    for (int w = 0; w < gFixedW_; ++w) {
      if (gExact_) {
        v[w] = i < 6 ? tt[i] : ((w >> (i - 6)) & 1) ? ~uint64_t(0) : 0;
        continue;
      }
      uint64_t r = xorshift(seed);
      int kind = w < 64 ? 0 : 2 + (w - 64) % 6;  // 0: 1/2; 2k: 2^-k; 2k+1: 1 - 2^-k
      for (int j = 2; j <= kind; j += 2) r &= xorshift(seed);
      if (kind >= 3 && (kind & 1)) r = ~r;
      v[w] = r;
    }
  }
  gW_ = gFixedW_;
  simulateColumns(0, gW_);
  pendCi_.assign(nCi, 0);
  nPend_ = 0;
}

// Simulates the AND nodes for words [w0, w1) from the CI values in gsim_.
void KlFlex::simulateColumns(int w0, int w1) {
  if (constId_ >= 0)
    for (int w = w0; w < w1; ++w) gsim_[(size_t)constId_ * gWmax_ + w] = ~uint64_t(0);
  for (int x : order_) {
    const uint64_t* a = &gsim_[(size_t)fin0_[x] * gWmax_];
    const uint64_t* b = &gsim_[(size_t)fin1_[x] * gWmax_];
    uint64_t ia = cmp0_[x] ? ~uint64_t(0) : 0, ib = cmp1_[x] ? ~uint64_t(0) : 0;
    uint64_t* o = &gsim_[(size_t)x * gWmax_];
    for (int w = w0; w < w1; ++w) o[w] = (a[w] ^ ia) & (b[w] ^ ib);
  }
}

// Keeps the CI values of the current SAT model as a pattern for the next
// windows (CIs outside the encoded cone get random values).
void KlFlex::addWitness() {
  if (gExact_) return;
  size_t nCi = cis_.size();
  if (recent_.size() < kRecent * nCi) recent_.assign(kRecent * nCi, 0);
  char* rw = &recent_[(nRecent_++ % kRecent) * nCi];
  for (size_t i = 0; i < nCi; ++i) {
    int v = varC_[cis_[i]];
    bool bit = v >= 0 ? sat_->value(v) != 0 : (xorshift(poolSeed_) & 1);
    if (bit) pendCi_[i] |= uint64_t(1) << nPend_;
    rw[i] = bit;
  }
  if (++nPend_ == 64) flushWitnesses();
}

void KlFlex::flushWitnesses() {
  if (nPend_ == 0) return;
  int w = gW_ < gWmax_ ? gW_++ : gFixedW_ + (gNextPool_++ % poolWords_);
  for (size_t i = 0; i < cis_.size(); ++i) {
    uint64_t bits = pendCi_[i];
    for (int q = nPend_; q < 64; ++q) bits |= ((bits >> (q % nPend_)) & 1) << q;
    gsim_[(size_t)cis_[i] * gWmax_ + w] = bits;
    pendCi_[i] = 0;
  }
  nPend_ = 0;
  simulateColumns(w, w + 1);
}

// Forces the roots R to c and propagates the difference through their TFO
// for W <= kChunk words of patterns whose node values are base(id, i); only
// the patterns in rootMask[i] are forced. out[i] receives the patterns in
// which some PO changes. Nodes are processed in topological order through a
// bitset of pending positions; propagation stops where the difference
// vanishes. Uses rj_ to recognize the roots.
template <class Base>
void KlFlex::forceSim(const std::vector<int>& R, int c, int W, const Base& base,
                      const uint64_t* rootMask, uint64_t* out) {
  int m = (int)R.size();
  for (int i = 0; i < W; ++i) out[i] = 0;
  unsigned ds = ++dstamp_;
  int hiPos = -1, loWord = INT_MAX;
  uint64_t d[kChunk];
  auto diffOf = [&](int y, int i) -> uint64_t {
    return dmark_[y] == ds ? dval_[(size_t)y * kChunk + i] : 0;
  };
  auto propagate = [&](int x) {  // x has difference d
    for (int k = foStart_[x]; k < foStart_[x + 1]; ++k) {
      int f = foList_[k];
      if (type_[f] == T_CO) {
        for (int i = 0; i < W; ++i) out[i] |= d[i];
      } else if (rj_[f] < 0) {
        int p = pos_[f];
        pend_[p >> 6] |= uint64_t(1) << (p & 63);
        hiPos = std::max(hiPos, p);
        loWord = std::min(loWord, p >> 6);
      }
    }
  };
  auto store = [&](int x) {
    dmark_[x] = ds;
    for (int i = 0; i < W; ++i) dval_[(size_t)x * kChunk + i] = d[i];
  };
  for (int j = 0; j < m; ++j) {
    int r = R[j];
    uint64_t cw = ((c >> (m - 1 - j)) & 1) ? ~uint64_t(0) : 0, any = 0;
    for (int i = 0; i < W; ++i) any |= (d[i] = (base(r, i) ^ cw) & rootMask[i]);
    store(r);  // the forced value of a root is read through its difference
    if (any) propagate(r);
  }
  for (int wd = loWord; wd <= (hiPos >> 6); ++wd) {
    while (pend_[wd]) {
      int p = (wd << 6) + __builtin_ctzll(pend_[wd]);
      pend_[wd] &= pend_[wd] - 1;
      int x = order_[p];
      int a = fin0_[x], b = fin1_[x];
      uint64_t ia = cmp0_[x] ? ~uint64_t(0) : 0, ib = cmp1_[x] ? ~uint64_t(0) : 0, any = 0;
      for (int i = 0; i < W; ++i) {
        uint64_t va = base(a, i) ^ diffOf(a, i), vb = base(b, i) ^ diffOf(b, i);
        any |= (d[i] = ((va ^ ia) & (vb ^ ib)) ^ base(x, i));
      }
      if (!any) continue;
      store(x);
      propagate(x);
    }
  }
}

// Searches a witness of the observability query (u, c) among random patterns
// (the leaves in freeMask being free): blocks of kChunk words with the CI
// leaves fixed to their values in u are simulated through the network, and
// forcing c is simulated for the patterns that produce a value of the cube.
// On success, osCis_ / osVal_ receive the CI values of the witness (as for a
// one-shot model).
bool KlFlex::deepSim(const Window& win, int u, int c, int freeMask, double seconds) {
  const std::vector<int>& L = win.L;
  const int n = (int)L.size(), W = kChunk;
  if (dsim_.size() < (size_t)nObj_ * W) dsim_.assign((size_t)nObj_ * W, 0);
  auto t0 = std::chrono::steady_clock::now();
  ++nDeepTry_;
  auto base = [this](int id, int i) -> uint64_t { return dsim_[(size_t)id * kChunk + i]; };
  uint64_t rel[kChunk], diff[kChunk];
  for (long long iter = 0;; ++iter) {
    if ((iter & 15) == 0 &&
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > seconds)
      return false;
    // Odd blocks: each word holds 64 mutations of a recent witness (each CI
    // flipped with probability 1/4 .. 1/32); even blocks: uniform patterns.
    size_t nCi = cis_.size();
    if ((iter & 1) && nRecent_ > 0) {
      long long nr = std::min<long long>(nRecent_, kRecent);
      for (int i = 0; i < W; ++i) {
        const char* rw = &recent_[(size_t)(xorshift(deepSeed_) % (uint64_t)nr) * nCi];
        int dens = 2 + i % 4;
        for (size_t q = 0; q < nCi; ++q) {
          uint64_t flip = xorshift(deepSeed_);
          for (int d = 1; d < dens; ++d) flip &= xorshift(deepSeed_);
          dsim_[(size_t)cis_[q] * W + i] = (rw[q] ? ~uint64_t(0) : 0) ^ flip;
        }
      }
    } else {
      for (int ci : cis_)
        for (int i = 0; i < W; ++i) dsim_[(size_t)ci * W + i] = xorshift(deepSeed_);
    }
    for (int j = 0; j < n; ++j)
      if (type_[L[j]] == T_CI && !((freeMask >> (n - 1 - j)) & 1)) {
        uint64_t v = ((u >> (n - 1 - j)) & 1) ? ~uint64_t(0) : 0;
        for (int i = 0; i < W; ++i) dsim_[(size_t)L[j] * W + i] = v;
      }
    if (constId_ >= 0)
      for (int i = 0; i < W; ++i) dsim_[(size_t)constId_ * W + i] = ~uint64_t(0);
    for (int x : order_) {
      const uint64_t* a = &dsim_[(size_t)fin0_[x] * W];
      const uint64_t* b = &dsim_[(size_t)fin1_[x] * W];
      uint64_t ia = cmp0_[x] ? ~uint64_t(0) : 0, ib = cmp1_[x] ? ~uint64_t(0) : 0;
      uint64_t* o = &dsim_[(size_t)x * W];
      for (int i = 0; i < W; ++i) o[i] = (a[i] ^ ia) & (b[i] ^ ib);
    }
    uint64_t any = 0;
    for (int i = 0; i < W; ++i) {
      uint64_t r = ~uint64_t(0);
      for (int j = 0; j < n; ++j)
        if (!((freeMask >> (n - 1 - j)) & 1))
          r &= ((u >> (n - 1 - j)) & 1) ? base(L[j], i) : ~base(L[j], i);
      any |= (rel[i] = r);
    }
    if (!any) continue;
    forceSim(win.R, c, W, base, rel, diff);
    for (int i = 0; i < W; ++i)
      if (diff[i]) {
        int b = __builtin_ctzll(diff[i]);
        osCis_.clear();
        osVal_.clear();
        for (int ci : cis_) {
          osCis_.push_back(ci);
          osVal_.push_back((char)((dsim_[(size_t)ci * W + i] >> b) & 1));
        }
        ++nDeepFound_;
        return true;
      }
  }
}

// Simulates the current SAT model (which produces leaf value u) under every
// forcing not yet excluded for u, and keeps the model as a pattern.
void KlFlex::witnessExclusions(const Window& win, int u, std::vector<uint64_t>& excl) {
  int nCv = 1 << win.R.size();
  auto base = [this](int id, int) -> uint64_t {
    int v = varC_[id];  // nodes outside the cone cannot reach a PO
    return v >= 0 && sat_->value(v) ? ~uint64_t(0) : 0;
  };
  uint64_t d, all = ~uint64_t(0);
  for (int c = 0; c < nCv; ++c) {
    if ((excl[u] >> c) & 1) continue;
    forceSim(win.R, c, 1, base, &all, &d);
    if (d) excl[u] |= uint64_t(1) << c;
  }
  addWitness();
}

// After a SAT answer that was expensive to find: the model and 63 neighbours
// (the model with one CI flipped, below the leaves for half of them, anywhere
// in the cone for the others) form a new pattern word of the pool, which is
// applied to the current window at once. A neighbour often keeps the path
// that the model sensitizes while producing another leaf value, which
// settles questions that would otherwise need SAT calls as hard as this one.
void KlFlex::mutantWord(const Window& win, std::vector<char>& produced,
                        std::vector<int>& rootVal, std::vector<uint64_t>& excl) {
  const std::vector<int>& L = win.L;
  const std::vector<int>& R = win.R;
  int n = (int)L.size(), m = (int)R.size(), nU = 1 << n, nCv = 1 << m;
  if (coneCis_.empty()) return;
  int w = gW_ < gWmax_ ? gW_++ : gFixedW_ + (gNextPool_++ % poolWords_);
  for (size_t i = 0; i < cis_.size(); ++i) {
    int v = varC_[cis_[i]];
    bool bit = v >= 0 ? sat_->value(v) != 0 : (xorshift(poolSeed_) & 1);
    gsim_[(size_t)cis_[i] * gWmax_ + w] = bit ? ~uint64_t(0) : 0;
  }
  for (int j = 1; j < 64; ++j) {
    const std::vector<int>& src = j < 32 && !leafCis_.empty() ? leafCis_ : coneCis_;
    int ci = src[xorshift(poolSeed_) % src.size()];
    gsim_[(size_t)ci * gWmax_ + w] ^= uint64_t(1) << j;
  }
  simulateColumns(w, w + 1);
  auto val = [&](int id) { return gsim_[(size_t)id * gWmax_ + w]; };
  uint64_t um[64];  // patterns of each leaf value
  um[0] = ~uint64_t(0);
  for (int i = 0; i < n; ++i) {
    uint64_t v = val(L[i]);
    for (int p = (1 << i) - 1; p >= 0; --p) {
      um[2 * p + 1] = um[p] & v;
      um[2 * p] = um[p] & ~v;
    }
  }
  for (int u = 0; u < nU; ++u)
    if (um[u] && !produced[u]) {
      int b = __builtin_ctzll(um[u]), rv = 0;
      for (int j = 0; j < m; ++j) rv = (rv << 1) | (int)((val(R[j]) >> b) & 1);
      produced[u] = 1;
      rootVal[u] = rv;
    }
  auto base = [&](int id, int) -> uint64_t { return gsim_[(size_t)id * gWmax_ + w]; };
  for (int c = 0; c < nCv; ++c) {
    uint64_t rel = 0, d;
    for (int u = 0; u < nU; ++u)
      if (produced[u] && rootVal[u] != c && !((excl[u] >> c) & 1)) rel |= um[u];
    if (!rel) continue;
    forceSim(R, c, 1, base, &rel, &d);
    for (int u = 0; u < nU; ++u)
      if (d & um[u]) excl[u] |= uint64_t(1) << c;
  }
  ++nMutantWords_;
}

void KlFlex::logSlow(const char* what, int res,
                     std::chrono::steady_clock::time_point since) {
  long long ms = (long long)std::chrono::duration_cast<std::chrono::milliseconds>(
                     std::chrono::steady_clock::now() - since).count();
  if (fVerbose && ms >= 500)
    fprintf(stderr, "  [sat] %s? %s in %lld ms (%s)\n", what,
            res == 1 ? "SAT" : res == -1 ? "UNSAT" : "UNDEC", ms, lastBy_);
}

void KlFlex::initFacts() {
  const long long cap = (long long)1 << 22;  // ints (16 MB)
  factsByNode_.assign(nObj_, std::vector<int>());
#ifdef KL_FORK
  nCpu_ = std::max(1L, sysconf(_SC_NPROCESSORS_ONLN));
  void* b = mmap(nullptr, 64, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  if (b != MAP_FAILED) {
    busy_ = (long*)b;
    *busy_ = 1;  // this process
  }
  void* m = mmap(nullptr, (size_t)cap * sizeof(int), PROT_READ | PROT_WRITE,
                 MAP_SHARED | MAP_ANON, -1, 0);
  if (m == MAP_FAILED) return;
  factMem_ = (int*)m;
  factCap_ = cap;
  *(long long*)factMem_ = 2;
#endif
}

void KlFlex::addFact(char kind, std::vector<int> lits, std::vector<int> force,
                     std::vector<int> freeR) {
  if (!factMem_) return;
  std::sort(lits.begin(), lits.end());
  std::sort(force.begin(), force.end());
  std::sort(freeR.begin(), freeR.end());
  long long len = 5 + (long long)(lits.size() + force.size() + freeR.size());
  long long pos = __atomic_fetch_add((long long*)factMem_, len, __ATOMIC_RELAXED);
  if (pos + len > factCap_) return;  // full
  int* r = factMem_ + pos;
  r[1] = kind, r[2] = (int)lits.size(), r[3] = (int)force.size(), r[4] = (int)freeR.size();
  int* q = r + 5;
  for (int x : lits) *q++ = x;
  for (int x : force) *q++ = x;
  for (int x : freeR) *q++ = x;
  __atomic_store_n(&r[0], (int)len, __ATOMIC_RELEASE);
  ++nFactsAdded_;
}

void KlFlex::syncFacts() {
  if (!factMem_) return;
  long long used = __atomic_load_n((long long*)factMem_, __ATOMIC_ACQUIRE);
  while (factPos_ < used && factPos_ + 5 <= factCap_) {
    int len = __atomic_load_n(&factMem_[factPos_], __ATOMIC_ACQUIRE);
    if (len == 0) break;  // being written
    const int* r = factMem_ + factPos_;
    Fact f;
    f.kind = (char)r[1];
    const int* q = r + 5;
    f.lits.assign(q, q + r[2]);
    q += r[2];
    f.force.assign(q, q + r[3]);
    q += r[3];
    f.freeR.assign(q, q + r[4]);
    int idx = (int)facts_.size();
    if (f.kind == 0 && !f.lits.empty()) factsByNode_[f.lits[0] >> 1].push_back(idx), sdcFacts_.push_back(idx);
    else if (f.kind == 1 && !f.force.empty()) factsByNode_[f.force[0] >> 1].push_back(idx);
    else if (f.kind == 1) factsNoForce_.push_back(idx);
    facts_.push_back(std::move(f));
    factPos_ += len;
  }
}

// SDC facts as clauses of copy C (they hold in the network): the shared
// solver gets the facts it does not have yet; a solver of a single window
// gets the facts on nodes of its cone.
void KlFlex::addFactClauses(bool shared) {
  syncFacts();
  std::vector<int> cl;
  auto addF = [&](const Fact& f) {
    cl.clear();
    for (int x : f.lits) {
      int v = varC_[x >> 1];
      if (v < 0) return;
      cl.push_back(Abc_Var2Lit(v, x & 1));
    }
    sat_->addClause(cl.data(), (int)cl.size());
  };
  if (shared) {
    for (; sdcInShared_ < sdcFacts_.size(); ++sdcInShared_) addF(facts_[sdcFacts_[sdcInShared_]]);
    return;
  }
  for (int x : cone_)
    for (int fi : factsByNode_[x])
      if (facts_[fi].kind == 0) addF(facts_[fi]);
}

// Local proof of unproducible leaf values. A window below the leaves is
// grown greedily while it has at most maxIn inputs; all input values are
// enumerated and simulated up to the leaves. A leaf value that is never
// reached cannot be produced by the network (the actual input values are a
// subset of all of them). Returns the mask of the leaf values reached.
std::vector<char> KlFlex::localReachable(const std::vector<int>& L, int maxIn) {
  int n = (int)L.size(), nU = 1 << n;
  // Frontier F (window inputs) and inside nodes; marks: inF = 1, inside = 2.
  std::vector<int> F(L.begin(), L.end()), inside;
  std::sort(F.begin(), F.end());
  F.erase(std::unique(F.begin(), F.end()), F.end());
  unsigned sF = ++stamp_, sIn = ++stamp_;
  for (int x : F) mark_[x] = sF;
  auto isNew = [&](int y) {  // would y become a new window input?
    return type_[y] != T_CONST && mark_[y] != sF && mark_[y] != sIn;
  };
  const int kMaxInside = 400;
  for (;;) {
    int best = -1, bestCost = 3;
    for (size_t i = 0; i < F.size(); ++i) {
      int x = F[i];
      if (type_[x] != T_AND) continue;
      int cost = isNew(fin0_[x]) + isNew(fin1_[x]) - 1;
      if (cost < bestCost || (cost == bestCost && pos_[x] > pos_[F[best]])) {
        best = (int)i;
        bestCost = cost;
      }
    }
    if (best < 0 || (int)F.size() + bestCost > maxIn || (int)inside.size() >= kMaxInside) break;
    int x = F[best];
    F[best] = F.back();
    F.pop_back();
    mark_[x] = sIn;
    inside.push_back(x);
    int g[2] = {fin0_[x], fin1_[x]};
    for (int y : g)
      if (isNew(y)) {
        mark_[y] = sF;
        F.push_back(y);
      }
  }
  std::vector<char> reached(nU, 0);
  int nIn = (int)F.size();
  if (nIn > 20) {  // cannot enumerate: everything may be reachable
    std::fill(reached.begin(), reached.end(), 1);
    return reached;
  }
  std::sort(inside.begin(), inside.end(), [&](int a, int b) { return pos_[a] < pos_[b]; });
  int W = nIn <= 6 ? 1 : 1 << (nIn - 6);
  // Local values: index by slot in lval_ (F first, then inside nodes).
  for (int i = 0; i < nIn; ++i) cvar_[F[i]] = i;
  for (size_t i = 0; i < inside.size(); ++i) cvar_[inside[i]] = nIn + (int)i;
  lval_.assign((size_t)(nIn + inside.size()) * W, 0);
  const uint64_t tt[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull,
                          0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull,
                          0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  for (int i = 0; i < nIn; ++i)
    for (int w = 0; w < W; ++w)
      lval_[(size_t)i * W + w] = i < 6 ? tt[i] : ((w >> (i - 6)) & 1) ? ~uint64_t(0) : 0;
  auto val = [&](int y, int w) -> uint64_t {
    return type_[y] == T_CONST ? ~uint64_t(0) : lval_[(size_t)cvar_[y] * W + w];
  };
  for (int x : inside) {
    uint64_t ia = cmp0_[x] ? ~uint64_t(0) : 0, ib = cmp1_[x] ? ~uint64_t(0) : 0;
    uint64_t* o = &lval_[(size_t)cvar_[x] * W];
    for (int w = 0; w < W; ++w) o[w] = (val(fin0_[x], w) ^ ia) & (val(fin1_[x], w) ^ ib);
  }
  // Leaf values reached, by splitting on one leaf at a time.
  umask_.assign((size_t)W, ~uint64_t(0));
  for (int i = 0; i < n; ++i) {
    size_t cnt = (size_t)1 << i;
    umask2_.resize(cnt * 2 * W);
    for (size_t p = 0; p < cnt; ++p)
      for (int w = 0; w < W; ++w) {
        uint64_t v = val(L[i], w), mk = umask_[p * W + w];
        umask2_[(2 * p) * W + w] = mk & ~v;
        umask2_[(2 * p + 1) * W + w] = mk & v;
      }
    umask_.swap(umask2_);
  }
  for (int u = 0; u < nU; ++u)
    for (int w = 0; w < W && !reached[u]; ++w) reached[u] = umask_[(size_t)u * W + w] != 0;
  for (int x : F) cvar_[x] = -1;
  for (int x : inside) cvar_[x] = -1;
  return reached;
}

static const std::chrono::milliseconds kExpensive(2);  // SAT answers worth a mutant word
// Ladder of a hard query (seconds): incremental solver, deep simulation
// (between kDeepSimMin and kDeepSimMax, following its success rate),
// incremental solver again, a longer deep simulation (when such searches
// have succeeded before), one-shot solver.
static const double kQuickTry = 0.2;
static const double kDeepSimMin = 0.05, kDeepSimMax = 0.6;
static const double kEscalate = 1.0;
static const double kDeepSimLong = 20.0;  // the second deep simulation (scaled by its success rates)

// The parent of a worker process (0 in the parent itself). A worker whose
// parent is gone stops (see oneShotTerminate and runParallel).
static long gParentPid = 0;
static bool parentGone() {
#ifdef KL_FORK
  return gParentPid != 0 && (long)getppid() != gParentPid;
#else
  return false;
#endif
}

// A one-shot solver run on a CNF (DIMACS literals, clauses terminated by 0).
struct OneShotRun {
  int kind = 1;  // 1: Kissat, 2: CaDiCaL
  const std::vector<int>* cnf = nullptr;
  const std::vector<int>* ciVars = nullptr;  // variables whose values are read for SAT
  std::atomic<int>* stop = nullptr;          // set by the first run that answers
  int* incStop = nullptr;                    // stop flag of the incremental solver
  int res = 0;                               // 1 SAT, -1 UNSAT, 0 stopped
  std::vector<char> val;                     // values of ciVars for SAT
  unsigned calls = 0;
};

static void oneShotRun(OneShotRun* r);
#ifdef KL_FORK
static void* oneShotThread(void* p) {
  oneShotRun((OneShotRun*)p);
  return nullptr;
}
#endif

static int oneShotTerminate(void* p) {
  OneShotRun* r = (OneShotRun*)p;
  if (r->stop && r->stop->load(std::memory_order_relaxed)) return 1;
  return (++r->calls & 1023) == 0 && parentGone();
}

static void oneShotRun(OneShotRun* r) {
  int x;
  if (r->kind == 2) {
    CCaDiCaL* s = ccadical_init();
    ccadical_set_terminate(s, r, oneShotTerminate);
    for (int l : *r->cnf) ccadical_add(s, l);
    x = ccadical_solve(s);
    if (x == 10)
      for (int v : *r->ciVars) r->val.push_back(ccadical_val(s, v) > 0);
    ccadical_release(s);
  } else {
    kissat* s = kissat_init();
    kissat_set_terminate(s, r, oneShotTerminate);
    for (int l : *r->cnf) kissat_add(s, l);
    x = kissat_solve(s);
    if (x == 10)
      for (int v : *r->ciVars) r->val.push_back(kissat_value(s, v) > 0);
    kissat_release(s);
  }
  r->res = x == 10 ? 1 : x == 20 ? -1 : 0;
  if (r->res && r->stop) r->stop->store(1);
  if (r->res && r->incStop) __atomic_store_n(r->incStop, 1, __ATOMIC_RELAXED);
}

// One-shot SAT call for a hard query: forcing c of the roots (c < 0: "is u
// produced?"; the leaves in freeMask are free), with the leaf values, the
// forcing and mu as unit clauses, so that the solver's preprocessing can
// simplify the CNF with them. The CNF
// holds copy C (cone_, or the TFI of the leaves for c < 0) and, for c >= 0,
// copy C' of the TFO of the roots in the cone with D-chain clauses, as in
// satPhase. For a satisfiable query, osCis_ / osVal_ receive the CI values.
// With incAs, the incremental solver works on the same query (assumptions
// incAs) at the same time. Returns 1 (SAT, one-shot model), 2 (SAT, model of
// the incremental solver), -1 (UNSAT), -2 (UNSAT, by the incremental solver)
// or 0.
int KlFlex::oneShot(const Window& win, int u, int c, int freeMask,
                    std::vector<int>* incAs) {
  const std::vector<int>& L = win.L;
  const std::vector<int>& R = win.R;
  int n = (int)L.size(), m = (int)R.size();
  bool obs = c >= 0;
  if ((int)osVar_.size() < nObj_) osVar_.assign(nObj_, 0), osVar2_.assign(nObj_, 0);
  std::vector<int> nodes;
  if (obs) {
    nodes = cone_;
  } else {  // TFI of the leaves
    unsigned seen = ++stamp_;
    std::vector<int>& st = stackBuf_;
    st.assign(L.begin(), L.end());
    while (!st.empty()) {
      int x = st.back();
      st.pop_back();
      if (mark_[x] == seen) continue;
      mark_[x] = seen;
      nodes.push_back(x);
      if (type_[x] == T_AND) st.push_back(fin0_[x]), st.push_back(fin1_[x]);
    }
  }
  int nv = 0;
  for (int x : nodes) osVar_[x] = ++nv;
  std::vector<int>& cnf = osCnf_;  // clauses, each terminated by 0
  cnf.clear();
  auto add = [&](std::initializer_list<int> lits) {
    cnf.insert(cnf.end(), lits.begin(), lits.end());
    cnf.push_back(0);
  };
  auto addv = [&](const std::vector<int>& lits) {
    cnf.insert(cnf.end(), lits.begin(), lits.end());
    cnf.push_back(0);
  };
  auto litC = [&](int y, int cmp) { return cmp ? -osVar_[y] : osVar_[y]; };
  for (int x : nodes) {
    if (type_[x] == T_CONST) {
      add({osVar_[x]});
    } else if (type_[x] == T_AND) {
      int o = osVar_[x], a = litC(fin0_[x], cmp0_[x]), b = litC(fin1_[x], cmp1_[x]);
      add({-o, a});
      add({-o, b});
      add({o, -a, -b});
    }
  }
  for (int i = 0; i < n; ++i)
    if (!((freeMask >> (n - 1 - i)) & 1)) add({((u >> (n - 1 - i)) & 1) ? osVar_[L[i]] : -osVar_[L[i]]});
  if (obs) {
    int T = ++nv;  // constant true
    add({T});
    int pFree[kMaxL];  // variables of the free roots in C'
    for (int j = 0; j < m; ++j) pFree[j] = ((osRootFree_ >> (m - 1 - j)) & 1) ? ++nv : 0;
    for (int x : tfo_)
      if (osVar_[x]) osVar2_[x] = ++nv;
    auto litP = [&](int y, int cmp) {  // the value of y in C'
      int j = rj_[y];
      int l = j >= 0 ? (pFree[j] ? pFree[j] : ((c >> (m - 1 - j)) & 1) ? T : -T)
                     : osVar2_[y] ? osVar2_[y] : osVar_[y];
      return cmp ? -l : l;
    };
    for (int x : tfo_)
      if (osVar2_[x]) {
        int o = osVar2_[x], a = litP(fin0_[x], cmp0_[x]), b = litP(fin1_[x], cmp1_[x]);
        add({-o, a});
        add({-o, b});
        add({o, -a, -b});
      }
    std::vector<int> big;
    int nd = (int)drivers_.size();
    std::vector<int> xv(nd);
    for (int i = 0; i < nd; ++i) {  // x_i -> (C value != C' value) at driver i
      int d = drivers_[i], a = litC(d, 0), b = litP(d, 0);
      xv[i] = ++nv;
      add({-xv[i], a, b});
      add({-xv[i], -a, -b});
      big.push_back(xv[i]);
    }
    addv(big);  // mu
    // D-chain clauses (difference variables of the roots and of C').
    std::vector<std::pair<int, int>> dMap;  // (node, difference variable)
    auto dvarOf = [&](int y) -> int {
      auto it = std::lower_bound(dMap.begin(), dMap.end(), std::make_pair(y, 0));
      return it != dMap.end() && it->first == y ? it->second : 0;
    };
    for (int r : R) dMap.push_back({r, ++nv});
    for (int x : tfo_)
      if (osVar2_[x]) dMap.push_back({x, ++nv});
    std::sort(dMap.begin(), dMap.end());
    auto chain = [&](int x) {
      int d = dvarOf(x), a = litC(x, 0), b = litP(x, 0);
      add({-d, a, b});
      add({-d, -a, -b});
      big.assign(1, -d);  // d_x -> some fanout differs
      for (int i = foStart_[x]; i < foStart_[x + 1]; ++i) {
        int f = foList_[i];
        if (type_[f] == T_AND && rj_[f] < 0 && osVar2_[f]) big.push_back(dvarOf(f));
      }
      auto it = std::lower_bound(drivers_.begin(), drivers_.end(), x);
      if (it != drivers_.end() && *it == x) big.push_back(xv[it - drivers_.begin()]);
      addv(big);
      if (rj_[x] >= 0) return;
      big.assign(1, -d);  // d_x -> some fanin differs
      int g[2] = {fin0_[x], fin1_[x]};
      for (int y : g)
        if (int dy = dvarOf(y)) big.push_back(dy);
      addv(big);
    };
    for (int r : R) chain(r);
    for (int x : tfo_)
      if (osVar2_[x]) chain(x);
    for (int i = 0; i < nd; ++i) add({-xv[i], dvarOf(drivers_[i])});
  }
  {  // SDC facts on nodes of copy C
    syncFacts();
    std::vector<int> fl;
    for (int x : nodes)
      for (int fi : factsByNode_[x]) {
        const Fact& f = facts_[fi];
        if (f.kind != 0) continue;
        fl.clear();
        for (int y : f.lits) {
          int v = osVar_[y >> 1];
          if (!v) break;
          fl.push_back((y & 1) ? -v : v);
        }
        if (fl.size() == f.lits.size()) addv(fl);
      }
  }
  osCis_.clear();
  std::vector<int> ciVars;
  for (int x : nodes)
    if (type_[x] == T_CI) osCis_.push_back(x), ciVars.push_back(osVar_[x]);
  for (int x : nodes) osVar_[x] = 0;
  if (obs)
    for (int x : tfo_) osVar2_[x] = 0;
  // Kissat and/or CaDiCaL on threads, while this thread continues with the
  // incremental solver (if incAs is given); the first answer stops the others.
  OneShotRun runs[2];
  std::atomic<int> stop(0);
  int incStop = 0;
  bool inc = incAs && satKind == SAT_GLUCOSE;
  int nRuns = oneShotKind == 3 ? 2 : 1;
  for (int i = 0; i < nRuns; ++i) {
    runs[i].kind = oneShotKind == 3 ? 1 + i : oneShotKind;
    runs[i].cnf = &cnf;
    runs[i].ciVars = &ciVars;
    runs[i].stop = &stop;
    runs[i].incStop = inc ? &incStop : nullptr;
  }
  int res = 0;
  std::vector<char> onThread(nRuns, 0);
  int nThreads = 0;
#ifdef KL_FORK
  std::vector<pthread_t> ts;
  for (int i = inc ? 0 : 1; i < nRuns; ++i) {
    if (busy_ && __atomic_add_fetch(busy_, 1L, __ATOMIC_RELAXED) > nCpu_ + nCpu_ / 2) {
      __atomic_sub_fetch(busy_, 1L, __ATOMIC_RELAXED);  // too many threads already
      break;
    }
    pthread_t t;
    if (pthread_create(&t, nullptr, oneShotThread, &runs[i]) != 0) {
      if (busy_) __atomic_sub_fetch(busy_, 1L, __ATOMIC_RELAXED);
      break;
    }
    ts.push_back(t);
    onThread[i] = 1;
    ++nThreads;
  }
#endif
  // Without a thread for it, a run is done here, after the incremental
  // solver or instead of it (whichever has won more races so far).
  bool race = inc && onThread[0];
  if (inc && (race || nOneShotWins_[0] > nOneShotWins_[1])) {
    if (race) sat_->setStop(&incStop);
    int r = sat_->solve(incAs->data(), (int)incAs->size());
    sat_->setStop(nullptr);
    if (r != 0) {
      stop.store(1);
      res = r == 1 ? 2 : -2;
      if (race) ++nOneShotWins_[0];
    }
  } else {
    for (int i = 0; i < nRuns; ++i)
      if (!onThread[i] && !stop.load()) oneShotRun(&runs[i]);
  }
#ifdef KL_FORK
  for (pthread_t t : ts) pthread_join(t, nullptr);
  if (busy_ && nThreads) __atomic_sub_fetch(busy_, (long)nThreads, __ATOMIC_RELAXED);
#endif
  osVal_.clear();
  for (int i = 0; i < nRuns && !res; ++i)
    if (runs[i].res) {
      res = runs[i].res;
      osVal_ = runs[i].val;
      if (race) ++nOneShotWins_[1];
    }
  return res;
}

// Settles, with SAT, the leaf values not produced by the patterns and the
// forcings not observed by them. The solver holds copy C restricted to the
// TFI of the affected PO drivers, the leaves and the roots; copy C' of the
// TFO of the roots is added only when a forcing is still open.
void KlFlex::satPhase(const Window& win, std::vector<char>& produced,
                      std::vector<int>& rootVal, std::vector<uint64_t>& excl) {
  const std::vector<int>& L = win.L;
  const std::vector<int>& R = win.R;
  int n = (int)L.size(), m = (int)R.size(), nU = 1 << n;
  uint64_t full = m == 6 ? ~uint64_t(0) : ((uint64_t(1) << (1 << m)) - 1);
  auto openPairs = [&](int u) -> uint64_t {
    return produced[u] ? (~excl[u] & full & ~(uint64_t(1) << rootVal[u])) : 0;
  };
  auto anyOpen = [&]() {
    for (int u = 0; u < nU; ++u)
      if (openPairs(u)) return true;
    return false;
  };
  // Leaf values that a local window proves impossible need no SAT call.
  impossible_.assign(nU, 0);
  bool prodOpen = std::find(produced.begin(), produced.end(), 0) != produced.end();
  for (int maxIn : {12, 16}) {
    if (!prodOpen) break;
    std::vector<char> reached = localReachable(L, maxIn);
    prodOpen = false;
    for (int u = 0; u < nU; ++u) {
      if (produced[u] || impossible_[u]) continue;
      if (!reached[u]) {
        impossible_[u] = 1;
        ++nLocalProved_;
        std::vector<int> lits;
        for (int i = 0; i < n; ++i) lits.push_back(2 * L[i] + ((u >> (n - 1 - i)) & 1));
        addFact(0, lits, std::vector<int>(), std::vector<int>());
      } else {
        prodOpen = true;
      }
    }
  }
  if (!prodOpen && !anyOpen()) return;
  if (fVerbose) {
    int unseen = 0, open = 0;
    for (int u = 0; u < nU; ++u) {
      unseen += !produced[u] && !impossible_[u];
      open += __builtin_popcountll(openPairs(u));
    }
    fprintf(stderr, "  [sim] leaf values unseen=%d, open (u,c) pairs=%d  R=", unseen, open);
    for (int x : R) fprintf(stderr, "%d,", x);
    fprintf(stderr, " L=");
    for (int x : L) fprintf(stderr, "%d,", x);
    fprintf(stderr, "\n");
  }
  ++nSatWin_;

  // TFO of the roots (without the roots) and the drivers of affected POs.
  tfo_.clear();
  drivers_.clear();
  std::vector<int>& st = stackBuf_;
  unsigned seen = ++stamp_;
  st.assign(R.begin(), R.end());
  for (int r : R) mark_[r] = seen;
  while (!st.empty()) {
    int x = st.back();
    st.pop_back();
    for (int i = foStart_[x]; i < foStart_[x + 1]; ++i) {
      int f = foList_[i];
      if (type_[f] == T_CO) {
        drivers_.push_back(x);
      } else if (mark_[f] != seen) {
        mark_[f] = seen;
        st.push_back(f);
        if (rj_[f] < 0) tfo_.push_back(f);
      }
    }
  }
  std::sort(drivers_.begin(), drivers_.end());
  drivers_.erase(std::unique(drivers_.begin(), drivers_.end()), drivers_.end());

  // Copy C covers the TFI of the drivers, the leaves and the roots.
  cone_.clear();
  seen = ++stamp_;
  auto visit = [&](int start) {
    st.assign(1, start);
    while (!st.empty()) {
      int x = st.back();
      st.pop_back();
      if (mark_[x] == seen) continue;
      mark_[x] = seen;
      cone_.push_back(x);
      if (type_[x] == T_AND) {
        st.push_back(fin0_[x]);
        st.push_back(fin1_[x]);
      }
    }
  };
  for (int d : drivers_) visit(d);
  for (int u : L) visit(u);
  for (int r : R) visit(r);
  coneSum_ += (long long)cone_.size();
  coneCis_.clear();
  for (int x : cone_)
    if (type_[x] == T_CI) coneCis_.push_back(x);
  leafCis_.clear();  // CIs in the TFI of the leaves
  seen = ++stamp_;
  st.assign(L.begin(), L.end());
  while (!st.empty()) {
    int x = st.back();
    st.pop_back();
    if (mark_[x] == seen) continue;
    mark_[x] = seen;
    if (type_[x] == T_CI) leafCis_.push_back(x);
    else if (type_[x] == T_AND) st.push_back(fin0_[x]), st.push_back(fin1_[x]);
  }
  // A cone covering most of the network is encoded once in a solver shared
  // by consecutive overlapping windows, whose learned clauses then carry
  // over; small cones get a solver of their own.
  bool overlaps = false;
  for (size_t i = 0, j = 0; i < win.S.size() && j < prevS_.size() && !overlaps;) {
    if (win.S[i] == prevS_[j]) overlaps = true;
    else if (win.S[i] < prevS_[j]) ++i;
    else ++j;
  }
  bool shared = 2 * cone_.size() >= (size_t)nObj_;
  bool reuse = shared && sat_ && sharedLive_ && overlaps && satVars_ <= satLimit_;
  prevS_ = win.S;
  int cl[4];
  int nv = 0, act = -1;  // act guards the clauses of this window (shared solver)
  if (shared) {
    if (!reuse) buildSharedSolver();  // maps all nodes
    sharedLive_ = true;
    act = satVars_++;
    sat_->setNumVars(satVars_);
    winVars_.clear();
  } else {
    if (sharedLive_) {  // the shared solver mapped all nodes
      std::fill(varC_.begin(), varC_.end(), -1);
      sharedLive_ = false;
    }
    sat_.reset(new Sat(satKind));
    nv = 0;
    for (int x : cone_) varC_[x] = nv++;
    sat_->setNumVars(nv);
    for (int x : cone_) {
      if (type_[x] == T_CONST) {
        cl[0] = Abc_Var2Lit(varC_[x], 0);
        sat_->addClause(cl, 1);
      } else if (type_[x] == T_AND) {
        int o = varC_[x];
        int a = Abc_Var2Lit(varC_[fin0_[x]], cmp0_[x]), b = Abc_Var2Lit(varC_[fin1_[x]], cmp1_[x]);
        cl[0] = Abc_Var2Lit(o, 1), cl[1] = a, sat_->addClause(cl, 2);
        cl[0] = Abc_Var2Lit(o, 1), cl[1] = b, sat_->addClause(cl, 2);
        cl[0] = Abc_Var2Lit(o, 0), cl[1] = Abc_LitNot(a), cl[2] = Abc_LitNot(b);
        sat_->addClause(cl, 3);
      }
    }
  }
  addFactClauses(shared);
  // Variables of this window. With the shared solver they come from the
  // variables retired by earlier windows: all clauses that mention them,
  // learned ones included, contain the negation of an old activation literal,
  // which is now false, so they constrain nothing.
  auto newVar = [&]() -> int {
    if (!shared) return nv++;
    int v;
    if (!freeVars_.empty()) {
      v = freeVars_.back();
      freeVars_.pop_back();
      sat_->activate(v);
    } else {
      v = satVars_++;
    }
    winVars_.push_back(v);
    return v;
  };
  auto syncVars = [&]() { sat_->setNumVars(shared ? satVars_ : nv); };
  // Clauses of this window (guarded by act with the shared solver).
  std::vector<int> gl;
  auto addG = [&](std::initializer_list<int> lits) {
    gl.clear();
    if (act >= 0) gl.push_back(Abc_Var2Lit(act, 1));
    gl.insert(gl.end(), lits.begin(), lits.end());
    sat_->addClause(gl.data(), (int)gl.size());
  };
  auto addGv = [&](std::vector<int>& lits) {
    if (act >= 0) lits.push_back(Abc_Var2Lit(act, 1));
    sat_->addClause(lits.data(), (int)lits.size());
  };
  auto addAnd = [&](int o, int a, int b) {
    addG({Abc_Var2Lit(o, 1), a});
    addG({Abc_Var2Lit(o, 1), b});
    addG({Abc_Var2Lit(o, 0), Abc_LitNot(a), Abc_LitNot(b)});
  };
  std::vector<int> as;
  auto setLeaves = [&](int u) {
    as.clear();
    for (int i = 0; i < n; ++i)
      as.push_back(Abc_Var2Lit(varC_[L[i]], !((u >> (n - 1 - i)) & 1)));
  };
  // Solves the query in `as` (forcing c, or c < 0 for "is u produced?" with
  // the leaves in freeMask free). Hard queries go through a ladder: a short
  // try of the incremental solver, deep simulation (observability queries,
  // with a budget that follows its success rate), a longer try, and a
  // one-shot solver. A witness found by simulation or by the one-shot solver
  // is replayed in the incremental solver (all CIs of the cone fixed: no
  // search), whose model the code below reads.
  auto limitedSolve = [&](double sec) {
    if (fStress) return 0;  // (stress test: skip to the next step)
    sat_->setTimeLimit(sec);
    int r = sat_->solve(as.data(), (int)as.size());
    sat_->setTimeLimit(0);
    return r;
  };
  long long nQuery = 0;
  bool haveCore = false;  // the last UNSAT answer came with a final conflict
  auto solveQuery = [&](int u, int c, int freeMask) -> int {
    if (shared) addFactClauses(true);
    haveCore = true;
    lastBy_ = "glucose";
    if (!oneShotKind) return sat_->solve(as.data(), (int)as.size());
    ++nQuery;
    int res = limitedSolve(kQuickTry);
    if (res != 0) return res;
    bool found = false;  // osCis_ / osVal_ hold a witness
    if (c >= 0) {
      double budget = kDeepSimMax * (nDeepFound_ + 1) / (nDeepTry_ + 2);
      budget = fStress ? 1e-4 : std::max(kDeepSimMin, std::min(kDeepSimMax, budget));
      found = deepSim(win, u, c, freeMask, budget);
    }
    if (!found) {
      res = limitedSolve(kEscalate);
      if (res != 0) return res;
    }
    if (!found && c >= 0 && !fStress) {  // long deep simulation, if deep simulation
      double rate = (double)nDeepFound_ / (nDeepTry_ + 2);  // has been useful here
      double budget = kDeepSimLong * rate * rate * (nDeepLongFound_ + 1) / (nDeepLongTry_ + 2);
      if (budget >= kDeepSimMin) {
        ++nDeepLongTry_;
        found = deepSim(win, u, c, freeMask, budget);
        nDeepLongFound_ += found;
      }
    }
    if (!found && oneShotKind <= 3) {
      ++nOneShot_;
      res = oneShot(win, u, c, freeMask, fStress && (nQuery & 1) ? nullptr : &as);
      lastBy_ = res == 2 || res == -2 ? "glucose, parallel" : "one-shot";
      if (res == -2) return -1;  // answered by the incremental solver
      if (res == -1) {
        haveCore = false;
        return -1;
      }
      if (res == 2) return 1;
      found = res == 1;
    }
    if (found) {
      if (res != 1) lastBy_ = "deep simulation";
      size_t na = as.size();
      for (size_t i = 0; i < osCis_.size(); ++i)
        if (varC_[osCis_[i]] >= 0) as.push_back(Abc_Var2Lit(varC_[osCis_[i]], !osVal_[i]));
      res = sat_->solve(as.data(), (int)as.size());
      as.resize(na);
      if (res == 1) return 1;
    }
    do res = sat_->solve(as.data(), (int)as.size());  // fallback: no limit
    while (res == 0);
    return res;
  };

  // After an UNSAT answer with a final conflict: the positions of `as` whose
  // assumption the refutation did not use (bit i for as[i]).
  std::vector<int> fc;
  auto unusedAssumptions = [&]() -> uint64_t {
    if (!haveCore) return 0;
    sat_->finalConflict(fc);
    uint64_t unused = 0;
    for (size_t i = 0; i < as.size() && i < 64; ++i)
      if (std::find(fc.begin(), fc.end(), Abc_LitNot(as[i])) == fc.end()) unused |= uint64_t(1) << i;
    return unused;
  };

  // Facts (see Fact): the value of a node under leaf value u, if it is a
  // leaf, or a root of a produced u (else -1); and the fact checks.
  auto nodeValue = [&](int node, int u) -> int {
    for (int i = 0; i < n; ++i)
      if (L[i] == node) return (u >> (n - 1 - i)) & 1;
    if (rj_[node] >= 0 && produced[u]) return (rootVal[u] >> (m - 1 - rj_[node])) & 1;
    return -1;
  };
  auto litsHold = [&](const Fact& f, int u) {
    for (int x : f.lits)
      if (nodeValue(x >> 1, u) != (x & 1)) return false;
    return true;
  };
  auto impossibleByFact = [&](int u) {
    syncFacts();
    for (int i = 0; i < n; ++i)
      for (int fi : factsByNode_[L[i]])
        if (facts_[fi].kind == 0 && litsHold(facts_[fi], u)) return true;
    return false;
  };
  // (u, c) is unobservable by a fact: the fact's forced nodes are roots
  // forced to the same values, the roots that c changes are forced or free
  // in the fact, and its literals hold under u.
  auto safeByFact = [&](int u, int c) {
    if (!produced[u]) return false;
    syncFacts();
    int flipped = c ^ rootVal[u];
    auto applies = [&](const Fact& f) {
      if (f.kind != 1) return false;
      int covered = 0;
      for (int x : f.force) {
        int j = rj_[x >> 1];
        if (j < 0 || ((c >> (m - 1 - j)) & 1) != (x & 1)) return false;
        covered |= 1 << (m - 1 - j);
      }
      for (int y : f.freeR)
        if (rj_[y] >= 0) covered |= 1 << (m - 1 - rj_[y]);
      return (flipped & ~covered) == 0 && litsHold(f, u);
    };
    for (int j = 0; j < m; ++j)
      for (int fi : factsByNode_[R[j]])
        if (applies(facts_[fi])) return true;
    for (int fi : factsNoForce_)
      if (applies(facts_[fi])) return true;
    return false;
  };

  // Leaf values not produced by the patterns. Open values that differ only
  // in some leaves are asked together, as the cube without these leaves: if
  // it is unsatisfiable, they are all impossible, otherwise the model
  // produces one of them (and the others stay open).
  auto isOpenU = [&](int v) { return !produced[v] && !impossible_[v]; };
  for (int u = 0; u < nU; ++u)
    if (isOpenU(u) && impossibleByFact(u)) impossible_[u] = 1, ++nFactHits_;
  for (int u = 0; u < nU; ++u) {
    while (isOpenU(u)) {
      if (impossibleByFact(u)) {
        impossible_[u] = 1, ++nFactHits_;
        break;
      }
      int freeMask = 0;  // bits of u (leaf i is bit n - 1 - i) left out of the cube
      for (int b = 0; b < n; ++b) {
        bool ok = true;
        for (int sub = freeMask;; sub = (sub - 1) & freeMask) {
          ok = ok && isOpenU(u ^ sub ^ (1 << b));
          if (!ok || sub == 0) break;
        }
        if (ok) freeMask |= 1 << b;
      }
      setLeaves(u);
      for (int i = n - 1; i >= 0; --i)
        if ((freeMask >> (n - 1 - i)) & 1) as.erase(as.begin() + i);
      ++nSat_;
      auto q0 = std::chrono::steady_clock::now();
      int res = solveQuery(u, -1, freeMask);
      logSlow("produced", res, q0);
      nProdSat_ += res == 1;
      if (res != 1) {
        // Leaves whose value the refutation did not use are free as well;
        // the impossible cube is kept as a clause (implied by copy C).
        uint64_t unused = unusedAssumptions();
        std::vector<int> lemma;
        for (int i = 0, k = 0; i < n; ++i) {
          if ((freeMask >> (n - 1 - i)) & 1) continue;
          if ((unused >> k) & 1) freeMask |= 1 << (n - 1 - i);
          else lemma.push_back(Abc_LitNot(as[k]));
          ++k;
        }
        if (!lemma.empty()) sat_->addClause(lemma.data(), (int)lemma.size());
        std::vector<int> lits;
        for (int i = 0; i < n; ++i)
          if (!((freeMask >> (n - 1 - i)) & 1)) lits.push_back(2 * L[i] + ((u >> (n - 1 - i)) & 1));
        addFact(0, lits, std::vector<int>(), std::vector<int>());
        for (int sub = freeMask;; sub = (sub - 1) & freeMask) {
          impossible_[u ^ sub] = 1;
          if (sub == 0) break;
        }
        continue;
      }
      int v = 0, rv = 0;  // leaf value and root value of the model
      for (int i = 0; i < n; ++i) v = (v << 1) | sat_->value(varC_[L[i]]);
      for (int j = 0; j < m; ++j) rv = (rv << 1) | sat_->value(varC_[R[j]]);
      produced[v] = 1;
      rootVal[v] = rv;
      witnessExclusions(win, v, excl);
      if (std::chrono::steady_clock::now() - q0 >= kExpensive) mutantWord(win, produced, rootVal, excl);
    }
  }

  // Forcings not observed by the patterns, with copy C'.
  if (anyOpen() && !drivers_.empty()) {
    std::sort(tfo_.begin(), tfo_.end(), [&](int a, int b) { return pos_[a] < pos_[b]; });
    std::vector<int> pv(m);
    for (int j = 0; j < m; ++j) pv[j] = newVar();
    for (int x : tfo_)
      if (varC_[x] >= 0) cvar_[x] = newVar();  // others cannot reach a PO
    int nd = (int)drivers_.size();
    std::vector<int> xv(nd);
    for (int i = 0; i < nd; ++i) xv[i] = newVar();
    int mu = newVar();
    for (int j = 0; j < m; ++j) dvar_[R[j]] = newVar();  // difference variables
    for (int x : tfo_)
      if (cvar_[x] >= 0) dvar_[x] = newVar();
    syncVars();
    auto litOf = [&](int y, int cmp) {
      int v = rj_[y] >= 0 ? pv[rj_[y]] : cvar_[y] >= 0 ? cvar_[y] : varC_[y];
      return Abc_Var2Lit(v, cmp);
    };
    for (int x : tfo_)
      if (cvar_[x] >= 0) addAnd(cvar_[x], litOf(fin0_[x], cmp0_[x]), litOf(fin1_[x], cmp1_[x]));
    std::vector<int> big(1, Abc_Var2Lit(mu, 1));  // mu -> some PO differs
    for (int i = 0; i < nd; ++i) {  // x_i -> (C value != C' value) at driver i
      int d = drivers_[i], a = Abc_Var2Lit(varC_[d], 0), b = litOf(d, 0);
      addG({Abc_Var2Lit(xv[i], 1), a, b});
      addG({Abc_Var2Lit(xv[i], 1), Abc_LitNot(a), Abc_LitNot(b)});
      big.push_back(Abc_Var2Lit(xv[i], 0));
    }
    addGv(big);
    // D-chain clauses, as in SAT-based ATPG. They are redundant: a witness has
    // a path of nodes that differ between C and C' from a root to a PO
    // driver, and setting the difference variables on that path only
    // satisfies them. They let the solver reason along sensitized paths and
    // refute quickly that a difference can reach a PO.
    auto chain = [&](int x) {
      int d = dvar_[x], a = Abc_Var2Lit(varC_[x], 0), b = litOf(x, 0);
      addG({Abc_Var2Lit(d, 1), a, b});
      addG({Abc_Var2Lit(d, 1), Abc_LitNot(a), Abc_LitNot(b)});
      big.assign(1, Abc_Var2Lit(d, 1));  // d_x -> some fanout differs
      for (int i = foStart_[x]; i < foStart_[x + 1]; ++i) {
        int f = foList_[i];
        if (type_[f] == T_AND && rj_[f] < 0 && dvar_[f] >= 0)
          big.push_back(Abc_Var2Lit(dvar_[f], 0));
      }
      auto it = std::lower_bound(drivers_.begin(), drivers_.end(), x);
      if (it != drivers_.end() && *it == x)
        big.push_back(Abc_Var2Lit(xv[it - drivers_.begin()], 0));
      addGv(big);
      if (rj_[x] >= 0) return;
      big.assign(1, Abc_Var2Lit(d, 1));  // d_x -> some fanin differs
      int g[2] = {fin0_[x], fin1_[x]};
      for (int y : g)
        if (dvar_[y] >= 0) big.push_back(Abc_Var2Lit(dvar_[y], 0));
      addGv(big);
    };
    for (int r : R) chain(r);
    for (int x : tfo_)
      if (cvar_[x] >= 0) chain(x);
    for (int i = 0; i < nd; ++i)  // x_i -> driver i differs
      addG({Abc_Var2Lit(xv[i], 1), Abc_Var2Lit(dvar_[drivers_[i]], 0)});
    // For each forcing c, the open leaf values u. A leaf value that cannot
    // give a witness for c (impossible, root value c, or proven safe) may be
    // merged into the cube of an open one, as for producibility: when the
    // cube is unsatisfiable, all its open pairs are proven.
    std::vector<uint64_t> safe(nU, 0);  // pairs (u, c) proven unobservable
    auto isOpenPair = [&](int v, int c) { return ((openPairs(v) & ~safe[v]) >> c) & 1; };
    auto mergeable = [&](int v, int c) {
      return !produced[v] || rootVal[v] == c || ((safe[v] >> c) & 1) || isOpenPair(v, c);
    };
    for (int c = 0; c < (1 << m); ++c)
      for (int u = 0; u < nU; ++u)
        if (isOpenPair(u, c) && safeByFact(u, c)) safe[u] |= uint64_t(1) << c, ++nFactHits_;
    for (int c = 0; c < (1 << m); ++c) {
      for (int u = 0; u < nU; ++u) {
        while (isOpenPair(u, c)) {  // witnesses may close pairs
          if (safeByFact(u, c)) {
            safe[u] |= uint64_t(1) << c, ++nFactHits_;
            break;
          }
          int freeMask = 0;
          for (int b = 0; b < n; ++b) {
            bool ok = true;
            for (int sub = freeMask;; sub = (sub - 1) & freeMask) {
              ok = ok && mergeable(u ^ sub ^ (1 << b), c);
              if (!ok || sub == 0) break;
            }
            if (ok) freeMask |= 1 << b;
          }
          // Roots left free as well: all pairs of the cube must be mergeable.
          // A root that adds no open pair is left free only if some root
          // stays forced (more general facts for other windows).
          int rootFreeQ = 0;
          for (int b = 0; b < m; ++b) {
            int cand = rootFreeQ | (1 << b);
            bool ok = true, gain = false;
            for (int sub = freeMask; ok; sub = (sub - 1) & freeMask) {
              for (int sc = cand; ok; sc = (sc - 1) & cand) {
                ok = mergeable(u ^ sub, c ^ sc);
                gain = gain || ((sc >> b) & 1 && isOpenPair(u ^ sub, c ^ sc));
                if (sc == 0) break;
              }
              if (sub == 0) break;
            }
            if (ok && (gain || (m > 1 && cand != (1 << m) - 1))) rootFreeQ = cand;
          }
          setLeaves(u);
          for (int i = n - 1; i >= 0; --i)
            if ((freeMask >> (n - 1 - i)) & 1) as.erase(as.begin() + i);
          for (int j = 0; j < m; ++j)
            if (!((rootFreeQ >> (m - 1 - j)) & 1))
              as.push_back(Abc_Var2Lit(pv[j], !((c >> (m - 1 - j)) & 1)));
          as.push_back(Abc_Var2Lit(mu, 0));
          if (act >= 0) as.push_back(Abc_Var2Lit(act, 0));
          ++nSat_;
          auto q0 = std::chrono::steady_clock::now();
          osRootFree_ = rootFreeQ;
          int res = solveQuery(u, c, freeMask);
          osRootFree_ = 0;
          logSlow("observable", res, q0);
          nObsSat_ += res == 1;
          nObsCalls_++;
          if (res == -1) {
            // Leaves and roots whose value the refutation did not use are
            // free: all pairs of the larger cubes are safe.
            uint64_t unused = unusedAssumptions();
            int k = 0, rootFree = rootFreeQ;
            for (int i = 0; i < n; ++i) {
              if ((freeMask >> (n - 1 - i)) & 1) continue;
              if ((unused >> k) & 1) freeMask |= 1 << (n - 1 - i);
              ++k;
            }
            for (int j = 0; j < m; ++j) {
              if ((rootFreeQ >> (m - 1 - j)) & 1) continue;
              if ((unused >> k) & 1) rootFree |= 1 << (m - 1 - j);
              ++k;
            }
            // Facts for other windows: the cube (unless it is a single pair
            // without a final conflict) with the forced and free roots; for
            // every leaf value v of the cube, the roots that c changes under v
            // and the free roots (windows sharing the leaves and roots of this
            // one reuse them).
            std::vector<int> lits, force, freeR;
            if (haveCore || freeMask || rootFree) {
              for (int i = 0; i < n; ++i)
                if (!((freeMask >> (n - 1 - i)) & 1)) lits.push_back(2 * L[i] + ((u >> (n - 1 - i)) & 1));
              for (int j = 0; j < m; ++j) {
                if ((rootFree >> (m - 1 - j)) & 1) freeR.push_back(R[j]);
                else force.push_back(2 * R[j] + ((c >> (m - 1 - j)) & 1));
              }
              addFact(1, lits, force, freeR);
            }
            for (int sub = freeMask;; sub = (sub - 1) & freeMask) {
              int v = u ^ sub;
              if (produced[v] && (rootVal[v] != c || rootFree)) {
                lits.clear(), force.clear(), freeR.clear();
                for (int i = 0; i < n; ++i) lits.push_back(2 * L[i] + ((v >> (n - 1 - i)) & 1));
                for (int j = 0; j < m; ++j) {
                  if ((rootFree >> (m - 1 - j)) & 1) freeR.push_back(R[j]);
                  else if (((c ^ rootVal[v]) >> (m - 1 - j)) & 1)
                    force.push_back(2 * R[j] + ((c >> (m - 1 - j)) & 1));
                }
                addFact(1, lits, force, freeR);
              }
              if (sub == 0) break;
            }
            for (int sub = freeMask;; sub = (sub - 1) & freeMask) {
              for (int sc = rootFree;; sc = (sc - 1) & rootFree) {
                safe[u ^ sub] |= uint64_t(1) << (c ^ sc);
                if (sc == 0) break;
              }
              if (sub == 0) break;
            }
            continue;
          }
          int v = 0, cv = 0;  // leaf and root values of the model: a witness for (v, cv)
          for (int i = 0; i < n; ++i) v = (v << 1) | sat_->value(varC_[L[i]]);
          for (int j = 0; j < m; ++j)
            cv = (cv << 1) | (((rootFreeQ >> (m - 1 - j)) & 1) ? sat_->value(pv[j]) : ((c >> (m - 1 - j)) & 1));
          excl[v] |= uint64_t(1) << cv;
          witnessExclusions(win, v, excl);
          if (std::chrono::steady_clock::now() - q0 >= kExpensive)
            mutantWord(win, produced, rootVal, excl);
        }
      }
    }
    for (int x : tfo_) cvar_[x] = dvar_[x] = -1;
    for (int r : R) dvar_[r] = -1;
  }
  if (shared) {  // retire the clauses and variables of this window
    cl[0] = Abc_Var2Lit(act, 1);
    sat_->addClause(cl, 1);
    for (int v : winVars_) {
      sat_->retire(v);
      freeVars_.push_back(v);
    }
    return;
  }
  for (int x : cone_) varC_[x] = -1;
  sat_.reset();
}

// Shared solver: copy C of the whole network, used by consecutive windows.
void KlFlex::buildSharedSolver() {
  sat_.reset(new Sat(satKind));
  freeVars_.clear();
  int nv = 0;
  for (int id = 0; id < nObj_; ++id)
    varC_[id] = (type_[id] == T_CONST || type_[id] == T_CI || type_[id] == T_AND) ? nv++ : -1;
  sat_->setNumVars(nv);
  int cl[3];
  if (constId_ >= 0) {
    cl[0] = Abc_Var2Lit(varC_[constId_], 0);
    sat_->addClause(cl, 1);
  }
  for (int x : order_) {
    int o = varC_[x];
    int a = Abc_Var2Lit(varC_[fin0_[x]], cmp0_[x]), b = Abc_Var2Lit(varC_[fin1_[x]], cmp1_[x]);
    cl[0] = Abc_Var2Lit(o, 1), cl[1] = a, sat_->addClause(cl, 2);
    cl[0] = Abc_Var2Lit(o, 1), cl[1] = b, sat_->addClause(cl, 2);
    cl[0] = Abc_Var2Lit(o, 0), cl[1] = Abc_LitNot(a), cl[2] = Abc_LitNot(b);
    sat_->addClause(cl, 3);
  }
  satVars_ = nv;
  satLimit_ = nv + std::max(4 * nv, 2000000);
  sdcInShared_ = 0;
  ++nSatBuild_;
}

std::vector<uint64_t> KlFlex::computeFlex(const Window& win) {
  const std::vector<int>& L = win.L;
  const std::vector<int>& R = win.R;
  int n = (int)L.size(), m = (int)R.size(), nU = 1 << n, nCv = 1 << m;
  uint64_t full = nCv == 64 ? ~uint64_t(0) : ((uint64_t(1) << nCv) - 1);
  for (int j = 0; j < m; ++j) rj_[R[j]] = j;
  std::vector<char> produced(nU, 0);
  std::vector<int> rootVal(nU, -1);
  std::vector<uint64_t> excl(nU, 0);
  int W = gW_;
  auto gbase = [this](int id, int w) -> uint64_t { return gsim_[(size_t)id * gWmax_ + w]; };

  // Patterns of each leaf value: split by one leaf at a time.
  umask_.assign((size_t)W, ~uint64_t(0));
  for (int i = 0; i < n; ++i) {
    size_t cnt = (size_t)1 << i;
    umask2_.resize(cnt * 2 * W);
    for (size_t p = 0; p < cnt; ++p)
      for (int w = 0; w < W; ++w) {
        uint64_t v = gbase(L[i], w), mk = umask_[p * W + w];
        umask2_[(2 * p) * W + w] = mk & ~v;
        umask2_[(2 * p + 1) * W + w] = mk & v;
      }
    umask_.swap(umask2_);
  }
  for (int u = 0; u < nU; ++u)
    for (int w = 0; w < W && !produced[u]; ++w)
      if (uint64_t mk = umask_[(size_t)u * W + w]) {
        int b = __builtin_ctzll(mk), rv = 0;
        for (int j = 0; j < m; ++j) rv = (rv << 1) | (int)((gbase(R[j], w) >> b) & 1);
        produced[u] = 1;
        rootVal[u] = rv;
      }
  // For every forcing c, simulate batches of the pattern words that still
  // matter: those of leaf values u with c undecided. Stop when none is left.
  int open[64], nOpen;
  int words[kChunk];
  uint64_t rel[kChunk], diff[kChunk];
  for (int c = 0; c < nCv; ++c) {
    auto collectOpen = [&]() {
      nOpen = 0;
      for (int u = 0; u < nU; ++u)
        if (produced[u] && rootVal[u] != c && !((excl[u] >> c) & 1)) open[nOpen++] = u;
    };
    collectOpen();
    int w = 0;
    while (nOpen > 0 && w < W) {
      int nb = 0;
      for (; w < W && nb < kChunk; ++w) {
        uint64_t r = 0;
        for (int k = 0; k < nOpen; ++k) r |= umask_[(size_t)open[k] * W + w];
        if (r) words[nb] = w, rel[nb++] = r;
      }
      if (nb == 0) break;
      auto base = [&](int id, int i) -> uint64_t {
        return gsim_[(size_t)id * gWmax_ + words[i]];
      };
      forceSim(R, c, nb, base, rel, diff);
      for (int k = 0; k < nOpen; ++k) {
        int u = open[k];
        for (int i = 0; i < nb; ++i)
          if (diff[i] & umask_[(size_t)u * W + words[i]]) {
            excl[u] |= uint64_t(1) << c;
            break;
          }
      }
      collectOpen();
    }
  }
  if (!gExact_) satPhase(win, produced, rootVal, excl);
  for (int j = 0; j < m; ++j) rj_[R[j]] = -1;
  std::vector<uint64_t> mask(nU);
  for (int u = 0; u < nU; ++u) mask[u] = produced[u] ? (~excl[u] & full) : full;
  return mask;
}

// Prints every KL cut (U, V) of window w: V = R plus up to l - |R| other
// nodes of S, whose values are unconstrained.
Window KlFlex::loadWindow(const WinRef& r) const {
  const int* p = winData_.data() + r.at;
  Window w;
  w.S.assign(p, p + r.nS);
  w.L.assign(p + r.nS, p + r.nS + r.nL);
  w.R.assign(p + r.nS + r.nL, p + r.nS + r.nL + r.nR);
  return w;
}

void KlFlex::flushOut() {
  if (outFd_ >= 0) {
    sendRecord(false);
    return;
  }
  fwrite(out_.data(), 1, out_.size(), stdout);
  out_.clear();
}

#ifdef KL_FORK
static bool writeAll(int fd, const char* p, size_t n) {
  while (n > 0) {
    ssize_t k = write(fd, p, n);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) return false;
    p += k;
    n -= (size_t)k;
  }
  return true;
}
#endif

void KlFlex::sendRecord(bool final) {
#ifdef KL_FORK
  uint64_t hdr[3] = {(uint64_t)curWin_, (uint64_t)out_.size(), final ? 1u : 0u};
  if (!writeAll(outFd_, (const char*)hdr, sizeof hdr) || !writeAll(outFd_, out_.data(), out_.size()))
    _exit(1);
#endif
  out_.clear();
}

void KlFlex::processWindow(size_t i) {
  curWin_ = i;
  Window w = loadWindow(wins_[i]);
  auto tw = std::chrono::steady_clock::now();
  long long sat0 = nSat_;
  std::vector<uint64_t> mask = computeFlex(w);
  if (fVerbose) {
    fprintf(stderr, "[window] |S|=%zu |L|=%zu |R|=%zu sat=%lld %lld ms  R=", w.S.size(),
            w.L.size(), w.R.size(), nSat_ - sat0,
            (long long)std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now() - tw).count());
    for (int x : w.R) fprintf(stderr, "%d,", x);
    fprintf(stderr, " L=");
    for (int x : w.L) fprintf(stderr, "%d,", x);
    fprintf(stderr, "\n");
  }
  printWindow(w, mask);
  if (outFd_ >= 0) sendRecord(true);
}

#ifdef KL_FORK
// Workers of the running parallel phase, stopped by the parent when it is
// terminated by a signal (e.g. a time limit).
static const int kStopSignals[] = {SIGTERM, SIGINT, SIGHUP, SIGALRM, SIGXCPU, SIGQUIT};
static const int kNumStopSignals = (int)(sizeof kStopSignals / sizeof kStopSignals[0]);
static volatile sig_atomic_t gNumWorkers = 0;
static pid_t gWorkerPids[64];
static void stopWorkersAndDie(int sig) {
  for (int i = 0; i < gNumWorkers; ++i) kill(gWorkerPids[i], SIGKILL);
  signal(sig, SIG_DFL);
  raise(sig);
}
#endif

// Processes windows first, first + 1, ... with worker processes, which take
// the next window from a shared counter (one at a time: hard windows tend to
// be neighbours) and inherit the state of this process (patterns, solver).
// Their output goes through pipes; the parent prints the output of each
// window once it is complete. A window that a worker did not complete (the
// worker failed) is processed here. Returns false if no worker could be
// started.
bool KlFlex::runParallel(size_t first, int procs) {
#ifdef KL_FORK
  void* shm = mmap(nullptr, 64, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  if (shm == MAP_FAILED) return false;
  long* next = (long*)shm;
  *next = 0;
  flushOut();
  fflush(stdout);
  fflush(stderr);
  pid_t parent = getpid();
  struct sigaction sa, oldSa[kNumStopSignals];
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = stopWorkersAndDie;
  sigemptyset(&sa.sa_mask);
  gNumWorkers = 0;
  for (int i = 0; i < kNumStopSignals; ++i) sigaction(kStopSignals[i], &sa, &oldSa[i]);
  procs = std::min(procs, (int)(sizeof gWorkerPids / sizeof gWorkerPids[0]));
  if (busy_) *busy_ = procs;  // the workers; this process waits
  struct Worker {
    pid_t pid;
    int fd;
    std::string buf, pending;
  };
  std::vector<Worker> ws;
  for (int p = 0; p < procs; ++p) {
    int fds[2];
    if (pipe(fds) != 0) break;
    pid_t pid = fork();
    if (pid < 0) {
      close(fds[0]);
      close(fds[1]);
      break;
    }
    if (pid == 0) {  // worker
      for (int i = 0; i < kNumStopSignals; ++i) signal(kStopSignals[i], SIG_DFL);
#ifdef __linux__
      prctl(PR_SET_PDEATHSIG, SIGKILL);  // do not outlive the parent
#endif
      gParentPid = (long)parent;
      if (parentGone()) _exit(1);
      close(fds[0]);
      for (Worker& w : ws) close(w.fd);
      outFd_ = fds[1];
      for (;;) {
        if (parentGone()) _exit(1);
        size_t i = first + (size_t)__atomic_fetch_add(next, 1L, __ATOMIC_RELAXED);
        if (i >= wins_.size()) break;
        processWindow(i);
      }
      if (busy_) __atomic_sub_fetch(busy_, 1L, __ATOMIC_RELAXED);  // no window left: CPU free
      close(outFd_);
      if (fVerbose)
        fprintf(stderr,
                "[worker %d] sat_calls=%lld one_shot=%lld (wins inc %lld / one-shot %lld) "
                "deep_sim found %lld of %lld (long %lld of %lld) facts added %lld used %lld\n",
                p, nSat_, nOneShot_, nOneShotWins_[0], nOneShotWins_[1], nDeepFound_,
                nDeepTry_, nDeepLongFound_, nDeepLongTry_, nFactsAdded_, nFactHits_);
      _exit(0);
    }
    close(fds[1]);
    ws.push_back({pid, fds[0], std::string(), std::string()});
    gWorkerPids[gNumWorkers] = pid;
    gNumWorkers = gNumWorkers + 1;
  }
  if (busy_) __atomic_add_fetch(busy_, (long)ws.size() - procs, __ATOMIC_RELAXED);
  if (ws.empty()) {
    if (busy_) *busy_ = 1;
    for (int i = 0; i < kNumStopSignals; ++i) sigaction(kStopSignals[i], &oldSa[i], nullptr);
    munmap(shm, 64);
    return false;
  }
  std::vector<char> done(wins_.size(), 0);
  std::vector<pollfd> pfd;
  std::vector<size_t> who;
  std::vector<char> tmp(1 << 16);
  size_t open = ws.size();
  while (open > 0) {
    pfd.clear();
    who.clear();
    for (size_t j = 0; j < ws.size(); ++j)
      if (ws[j].fd >= 0) {
        pollfd p;
        p.fd = ws[j].fd, p.events = POLLIN, p.revents = 0;
        pfd.push_back(p);
        who.push_back(j);
      }
    if (poll(pfd.data(), (nfds_t)pfd.size(), -1) < 0) {
      if (errno == EINTR) continue;
      break;
    }
    for (size_t q = 0; q < pfd.size(); ++q) {
      if (!pfd[q].revents) continue;
      Worker& w = ws[who[q]];
      ssize_t k = read(w.fd, tmp.data(), tmp.size());
      if (k < 0 && errno == EINTR) continue;
      if (k <= 0) {
        close(w.fd);
        w.fd = -1;
        --open;
        continue;
      }
      w.buf.append(tmp.data(), (size_t)k);
      size_t at = 0;
      uint64_t hdr[3];
      while (w.buf.size() - at >= sizeof hdr) {
        memcpy(hdr, w.buf.data() + at, sizeof hdr);
        if (w.buf.size() - at - sizeof hdr < hdr[1]) break;
        w.pending.append(w.buf, at + sizeof hdr, (size_t)hdr[1]);
        at += sizeof hdr + (size_t)hdr[1];
        if (hdr[2]) {  // the window is complete
          fwrite(w.pending.data(), 1, w.pending.size(), stdout);
          w.pending.clear();
          if (hdr[0] < done.size()) done[hdr[0]] = 1;
        }
      }
      w.buf.erase(0, at);
    }
  }
  for (Worker& w : ws) {
    if (w.fd >= 0) close(w.fd);
    int st;
    while (waitpid(w.pid, &st, 0) < 0 && errno == EINTR) {
    }
  }
  gNumWorkers = 0;
  if (busy_) *busy_ = 1;
  for (int i = 0; i < kNumStopSignals; ++i) sigaction(kStopSignals[i], &oldSa[i], nullptr);
  munmap(shm, 64);
  for (size_t i = first; i < wins_.size(); ++i)
    if (!done[i]) processWindow(i);
  return true;
#else
  (void)first, (void)procs;
  return false;
#endif
}

static void appendDec(std::string& o, int x) {
  char b[16];
  int n = 0;
  do b[n++] = char('0' + x % 10), x /= 10;
  while (x);
  while (n) o += b[--n];
}

static void appendHex(std::string& o, uint64_t x) {
  char b[24];
  int n = 0;
  do b[n++] = "0123456789ABCDEF"[x & 15], x >>= 4;
  while (x);
  while (n) o += b[--n];
}

// Prints every KL cut (U, V) of window w: V = R plus up to l - |R| other
// nodes of S, whose values are unconstrained.
void KlFlex::printWindow(const Window& win, const std::vector<uint64_t>& maskR) {
  std::vector<int> extra;
  for (int x : win.S)
    if (!std::binary_search(win.R.begin(), win.R.end(), x)) extra.push_back(x);
  int room = l_ - (int)win.R.size();
  int nU = 1 << win.L.size(), mr = (int)win.R.size();
  std::string leaves;
  for (int u : win.L) leaves += ' ', appendDec(leaves, u);
  std::vector<int> pick, V, at(mr), crOf;
  auto emit = [&]() {
    V.assign(win.R.begin(), win.R.end());
    for (int i : pick) V.push_back(extra[i]);
    std::sort(V.begin(), V.end());
    int m = (int)V.size();
    for (int j = 0, q = 0; j < m; ++j)  // position of each root of R in V
      if (q < mr && V[j] == win.R[q]) at[q++] = j;
    crOf.resize(1 << m);  // root value of R inside each root value of V
    for (int c = 0; c < (1 << m); ++c) {
      int cr = 0;
      for (int q = 0; q < mr; ++q) cr = (cr << 1) | ((c >> (m - 1 - at[q])) & 1);
      crOf[c] = cr;
    }
    for (int j = 0; j < m; ++j) {
      if (j) out_ += ' ';
      appendDec(out_, V[j]);
    }
    out_ += ':';
    out_ += leaves;
    out_ += ':';
    for (int u = 0; u < nU; ++u) {
      uint64_t f = 0;
      for (int c = 0; c < (1 << m); ++c) f |= ((maskR[u] >> crOf[c]) & 1) << c;
      out_ += ' ';
      appendHex(out_, f);
    }
    if (fAll) out_ += " | ", appendDec(out_, (int)win.S.size());
    out_ += '\n';
    if (out_.size() > (1 << 20)) flushOut();
  };
  // Subsets of `extra` with at most `room` elements, depth first; next[d] is
  // the next index to try at depth d (= pick.size()).
  std::vector<int> next(1, 0);
  emit();
  while (!next.empty()) {
    int depth = (int)next.size() - 1, i = next.back();
    if (depth < room && i < (int)extra.size()) {
      next.back() = i + 1;
      pick.push_back(i);
      emit();
      next.push_back(i + 1);
    } else {
      next.pop_back();
      if (!pick.empty()) pick.pop_back();
    }
  }
}

void KlFlex::run() {
  auto t0 = std::chrono::steady_clock::now();
  computeCuts();
  auto t1 = std::chrono::steady_clock::now();
  prepass();
  buildIndexes();
  int bestPre = best_;
  newBuf_.assign(l_ + 1, std::vector<int>());
  if (fAll || fCount) {
    best_ = 0;
  } else {
    // Iterative deepening on l: the best window with fewer outputs is a lower
    // bound that makes the final search prune much more.
    int lFinal = l_;
    for (int lc = 2; lc < lFinal; ++lc) {
      l_ = lc;
      extend();
    }
    l_ = lFinal;
    winData_.clear();
    wins_.clear();
  }
  extend();
  if (fCount) {
    printf("windows %lld  kl_cuts %lld\n", nWin_, nKl_);
    return;
  }
  auto t2 = std::chrono::steady_clock::now();
  if (fVerbose)
    fprintf(stderr, "[search] best=%d windows=%zu nodes=%lld %lld ms\n", best_,
            wins_.size(), nSearch_,
            (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t2 - t0).count());
  // Process the windows ordered by roots, then leaves: neighbouring windows
  // tend to share logic, which helps the pattern pool and the shared solver.
  std::sort(wins_.begin(), wins_.end(), [&](const WinRef& a, const WinRef& b) {
    const int* pa = winData_.data() + a.at;
    const int* pb = winData_.data() + b.at;
    const int *ra = pa + a.nS + a.nL, *rb = pb + b.nS + b.nL;
    if (a.nR != b.nR || !std::equal(ra, ra + a.nR, rb))
      return std::lexicographical_compare(ra, ra + a.nR, rb, rb + b.nR);
    return std::lexicographical_compare(pa + a.nS, pa + a.nS + a.nL, pb + b.nS, pb + b.nS + b.nL);
  });
  if (!wins_.empty()) {
    globalSimInit();
    initFacts();
  }
  // The windows are independent. They are shared by worker processes when
  // SAT may be needed (patterns not exhaustive), when they take a while, or
  // when -P is given.
  int procs = nProcs > 0 ? nProcs : defaultProcs();
  for (size_t i = 0; i < wins_.size(); ++i) {
    if (procs > 1 && wins_.size() - i >= 2 &&
        (nProcs > 1 || !gExact_ || std::chrono::steady_clock::now() - t2 >= kSerialTime)) {
      if (runParallel(i, (int)std::min<size_t>(procs, wins_.size() - i))) break;
      procs = 1;  // no worker could be started
    }
    processWindow(i);
  }
  flushOut();
  fflush(stdout);
  auto t3 = std::chrono::steady_clock::now();
  if (fVerbose)
    fprintf(stderr, "[sat] produced-queries=%lld (SAT %lld) observable-queries=%lld (SAT %lld) avg-cone=%lld of %d\n",
            nSat_ - nObsCalls_, nProdSat_, nObsCalls_, nObsSat_,
            nSatWin_ ? coneSum_ / nSatWin_ : 0, nObj_);
  if (fVerbose) {
    auto ms = [](std::chrono::steady_clock::time_point a,
                 std::chrono::steady_clock::time_point b) {
      return (long long)std::chrono::duration_cast<std::chrono::milliseconds>(b - a).count();
    };
    fprintf(stderr,
            "[kl_flex] ands=%zu cuts=%zu prepass_best=%d best=%d windows=%zu "
            "search_nodes=%lld exact_sim=%d pattern_words=%d sat_windows=%lld "
            "sat_calls=%lld one_shot=%lld (wins inc %lld / one-shot %lld) deep_sim=%lld facts=%lld/%lld local_proofs=%lld mutant_words=%lld | cuts %lld ms, search %lld ms, "
            "flex %lld ms\n",
            order_.size(), cuts_.size(), bestPre, best_, wins_.size(),
            nSearch_, (int)gExact_, gW_, nSatWin_, nSat_, nOneShot_, nOneShotWins_[0], nOneShotWins_[1], nDeepFound_, nFactsAdded_, nFactHits_, nLocalProved_, nMutantWords_, ms(t0, t1),
            ms(t1, t2), ms(t2, t3));
  }
}

}  // namespace

// Debug aid for external checkers: dumps the AIG with ABC object IDs.
static void Lsv_DumpAig(Abc_Ntk_t* pNtk) {
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk, pObj, i) printf("I %d\n", Abc_ObjId(pObj));
  Abc_NtkForEachNode(pNtk, pObj, i)
    printf("A %d %d %d %d %d\n", Abc_ObjId(pObj), Abc_ObjFaninId0(pObj),
           Abc_ObjFaninC0(pObj), Abc_ObjFaninId1(pObj), Abc_ObjFaninC1(pObj));
  Abc_NtkForEachCo(pNtk, pObj, i)
    printf("O %d %d %d\n", Abc_ObjId(pObj), Abc_ObjFaninId0(pObj),
           Abc_ObjFaninC0(pObj));
}

int Lsv_CommandKlFlex(Abc_Frame_t* pAbc, int argc, char** argv) {
  Abc_Ntk_t* pNtk = Abc_FrameReadNtk(pAbc);
  bool fVerbose = false, fAll = false, fNoExh = false, fDump = false, fCount = false;
  int satKind = SAT_GLUCOSE;
  int nProcs = 0, oneShotKind = 1;
  bool fStress = false;
  int c, k, l;
  Extra_UtilGetoptReset();
  while ((c = Extra_UtilGetopt(argc, argv, "vasdnbP:K:Sh")) != EOF) {
    switch (c) {
      case 'v': fVerbose = true; break;
      case 'a': fAll = true; break;
      case 's': fNoExh = true; break;
      case 'd': fDump = true; break;
      case 'n': fCount = true; break;
      case 'b': satKind = SAT_BSAT; break;
      case 'P':
        nProcs = atoi(globalUtilOptarg);
        if (nProcs < 1) goto usage;
        break;
      case 'S': fStress = true; break;
      case 'K':
        oneShotKind = atoi(globalUtilOptarg);
        if (oneShotKind < 0 || oneShotKind > 4) goto usage;
        break;
      default: goto usage;
    }
  }
  if (!pNtk) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(pNtk)) {
    Abc_Print(-1, "Network is not a strashed AIG. Run \"strash\" first.\n");
    return 1;
  }
  if (fDump) {
    Lsv_DumpAig(pNtk);
    return 0;
  }
  if (argc != globalUtilOptind + 2) goto usage;
  k = atoi(argv[globalUtilOptind]);
  l = atoi(argv[globalUtilOptind + 1]);
  if (k < 1 || k > kMaxK || l < 1 || l > kMaxL) {
    Abc_Print(-1, "Require 1 <= k <= %d and 1 <= l <= %d.\n", kMaxK, kMaxL);
    return 1;
  }
  {
    KlFlex engine(pNtk, k, l);
    engine.fVerbose = fVerbose;
    engine.fAll = fAll;
    engine.fNoExhaustive = fNoExh;
    engine.fCount = fCount;
    engine.satKind = satKind;
    engine.nProcs = nProcs;
    engine.oneShotKind = oneShotKind;
    engine.fStress = fStress;
    engine.run();
  }
  return 0;

usage:
  Abc_Print(-2, "usage: lsv_kl_flex [-vasdnbSh] [-P num] [-K num] <k> <l>\n");
  Abc_Print(-2, "\t        prints the maximum KL cuts with |U| <= k, |V| <= l and their flexibility\n");
  Abc_Print(-2, "\t-v    : print statistics to stderr\n");
  Abc_Print(-2, "\t-a    : print all KL cuts followed by \"| size\" (testing)\n");
  Abc_Print(-2, "\t-s    : never use exhaustive simulation, always SAT (testing)\n");
  Abc_Print(-2, "\t-d    : dump the AIG with object IDs (testing)\n");
  Abc_Print(-2, "\t-n    : only count all KL cuts (testing)\n");
  Abc_Print(-2, "\t-b    : use ABC's bsat instead of Glucose (testing)\n");
  Abc_Print(-2, "\t-P num: number of worker processes (default: min(CPUs, 8), or CPUs / 2 with more\n");
  Abc_Print(-2, "\t        than 16 CPUs, at most %d)\n", kMaxProcs);
  Abc_Print(-2, "\t-K num: hard queries: 0 Glucose only, 1 + Kissat, 2 + CaDiCaL, 3 + both, 4 + no one-shot (default: 1)\n");
  Abc_Print(-2, "\t-S    : every SAT query goes through all the steps for hard queries (testing)\n");
  Abc_Print(-2, "\t-h    : print the command usage\n");
  return 1;
}
