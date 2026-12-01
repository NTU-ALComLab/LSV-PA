#include <algorithm>
#include <cstdint>

#include "ext-lsv/pa2/lsvKl.h"
#include "sat/glucose/AbcGlucose.h"

// Step 2: the flexibility of the maximum KL cuts.
//
// For a cut (U, V) we need, for every leaf value u, whether U = u can happen,
// and for every root value c whether forcing the roots to c can change a PO
// while U = u. Both questions are answered exactly with SAT on the miter of
// the handout, but most answers are found much more cheaply first:
//
// 1. Random simulation. The whole network is simulated once for a few
//    thousand random PI assignments (shared by all cuts). For a cut, every
//    assignment x gives a produced value u = U(x) together with its original
//    root value (always allowed), and simulating the TFO of V once per root
//    value c shows which c change a PO under x (so c is not allowed for u).
// 2. SAT, only for what is still undecided: a value u never seen in the
//    simulation (is it produced at all?), and a value c that no assignment
//    has ruled out yet (is it really allowed?). Every SAT answer comes with a
//    PI assignment, which is evaluated for all root values at once as well.
//
// The miter (copy C of N, copy C' with the roots replaced by new inputs p,
// mu = OR of the XORs of the PO pairs) is encoded into CNF directly, and only
// the part that matters:
//   - a PO outside the fanout cone of V has the same value in C and C', so
//     only the POs driven from the TFO of V enter mu;
//   - C' differs from C only inside the TFO of V, so C' gets new variables
//     only there and reuses the variables of C everywhere else;
//   - the question "is u produced" only needs the fanin cone of the leaves,
//     so the rest of the miter is added only once a question about some c
//     is asked.

namespace {

const int kWords = 32;  // 64 * kWords random PI assignments

// Glucose with literals 2 * var + complement.
class Sat {
 public:
  Sat() : s_(bmcg_sat_solver_start()) {}
  ~Sat() { bmcg_sat_solver_stop(s_); }
  void SetNVars(int n) { bmcg_sat_solver_set_nvars(s_, n); }
  void AddClause(int* lits, int n) { bmcg_sat_solver_addclause(s_, lits, n); }
  // v = 1
  void AddConst1(int v) {
    int lit = Abc_Var2Lit(v, 0);
    AddClause(&lit, 1);
  }
  // v = (a ^ ca) & (b ^ cb)
  void AddAnd(int v, int a, int b, int ca, int cb) {
    bmcg_sat_solver_add_and(s_, v, a, b, ca, cb, 0);
  }
  // v = a ^ b
  void AddXor(int v, int a, int b) {
    for (int i = 0; i < 4; ++i) {
      int ca = i & 1, cb = (i >> 1) & 1;  // a = ca and b = cb force v
      int lits[3] = {Abc_Var2Lit(a, ca), Abc_Var2Lit(b, cb),
                     Abc_Var2Lit(v, ca == cb)};
      AddClause(lits, 3);
    }
  }
  // 1 iff satisfiable under the assumptions.
  int Solve(int* lits, int n) {
    return bmcg_sat_solver_solve(s_, lits, n) == GLUCOSE_SAT;
  }
  int Value(int v) { return bmcg_sat_solver_read_cex_varvalue(s_, v); }

 private:
  bmcg_sat_solver* s_;
};

class FlexEngine {
 public:
  FlexEngine(Abc_Ntk_t* pNtk, int fSimulate);
  ~FlexEngine() { FreeSolver(); }
  void Compute(const Lsv_KlCut_t& cut, std::vector<unsigned>& flex);

 private:
  void Simulate();
  void Prepare(const Lsv_KlCut_t& cut);
  void SimulateCut(std::vector<char>& produced, std::vector<unsigned>& ok,
                   std::vector<unsigned>& bad);
  void StartSolver();
  void EncodeC(int id);
  void BuildMiter();
  void FreeSolver();
  void Clear();
  int CopyVar(int id) const;  // variable of node id in copy C'
  unsigned CopyMask(int id) const;
  unsigned BadValues();

  Abc_Ntk_t* pNtk_;
  int fSimulate_;
  std::vector<uint64_t> sim_;  // kWords words per node

  // The current cut.
  const std::vector<int>* roots_ = NULL;
  const std::vector<int>* leaves_ = NULL;
  int m_ = 0, n_ = 0;
  unsigned all_ = 0;            // 2^m ones
  std::vector<int> rootIdx_;    // index into roots, or -1
  std::vector<char> inTfo_;     // in the transitive fanout of V (V included)
  std::vector<int> tfo_;        // nodes with inTfo_ set
  std::vector<int> regionIdx_;  // index into region_, or -1
  std::vector<int> region_;     // TFO nodes that reach a driver, not roots
  std::vector<int> drivers_;    // distinct PO drivers in the TFO of V
  std::vector<char> isDriver_;
  std::vector<uint64_t> regionSim_;  // forced values of region_
  std::vector<unsigned> rootMask_;   // bit c set iff root j is 1 in c

  // SAT, built on demand for the current cut.
  Sat* sat_ = NULL;
  int nVars_ = 0;
  int fMiter_ = 0;              // p, C', XORs and mu are in the solver
  std::vector<int> varC_;       // variable in copy C, or -1
  std::vector<int> varCUsed_;   // nodes with varC_ set
  std::vector<int> varP_;       // variable in copy C' (index into region_)
  std::vector<int> varRoot_;    // p_j
  int varMu_ = 0;
  std::vector<unsigned> mask_;  // C' values of region_ for all c at once
  std::vector<int> lits_;
  std::vector<int> stack_, list_;
};

FlexEngine::FlexEngine(Abc_Ntk_t* pNtk, int fSimulate)
    : pNtk_(pNtk), fSimulate_(fSimulate) {
  int nObj = Abc_NtkObjNumMax(pNtk);
  rootIdx_.assign(nObj, -1);
  inTfo_.assign(nObj, 0);
  regionIdx_.assign(nObj, -1);
  isDriver_.assign(nObj, 0);
  varC_.assign(nObj, -1);
  if (fSimulate_) {
    Simulate();
  }
}

void FlexEngine::Simulate() {
  sim_.assign((size_t)Abc_NtkObjNumMax(pNtk_) * kWords, 0);
  uint64_t seed = 0x9E3779B97F4A7C15ull;
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachCi(pNtk_, pObj, i) {
    uint64_t* p = &sim_[(size_t)Abc_ObjId(pObj) * kWords];
    for (int w = 0; w < kWords; ++w) {
      seed ^= seed << 13;  // xorshift64
      seed ^= seed >> 7;
      seed ^= seed << 17;
      p[w] = seed;
    }
  }
  uint64_t* one = &sim_[(size_t)Abc_ObjId(Abc_AigConst1(pNtk_)) * kWords];
  std::fill(one, one + kWords, ~(uint64_t)0);
  // In a strashed AIG fanins have smaller IDs than their fanouts, so
  // ascending ID order is a topological order.
  Abc_AigForEachAnd(pNtk_, pObj, i) {
    uint64_t* p = &sim_[(size_t)Abc_ObjId(pObj) * kWords];
    const uint64_t* a = &sim_[(size_t)Abc_ObjFaninId0(pObj) * kWords];
    const uint64_t* b = &sim_[(size_t)Abc_ObjFaninId1(pObj) * kWords];
    uint64_t ca = Abc_ObjFaninC0(pObj) ? ~(uint64_t)0 : 0;
    uint64_t cb = Abc_ObjFaninC1(pObj) ? ~(uint64_t)0 : 0;
    for (int w = 0; w < kWords; ++w) {
      p[w] = (a[w] ^ ca) & (b[w] ^ cb);
    }
  }
}

void FlexEngine::Prepare(const Lsv_KlCut_t& cut) {
  roots_ = &cut.roots;
  leaves_ = &cut.leaves;
  m_ = (int)cut.roots.size();
  n_ = (int)cut.leaves.size();
  all_ = (1u << (1 << m_)) - 1;

  // Transitive fanout of V.
  tfo_.clear();
  for (int j = 0; j < m_; ++j) {
    rootIdx_[cut.roots[j]] = j;
    inTfo_[cut.roots[j]] = 1;
    tfo_.push_back(cut.roots[j]);
  }
  for (size_t t = 0; t < tfo_.size(); ++t) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, tfo_[t]);
    Abc_Obj_t* pFanout;
    int i;
    Abc_ObjForEachFanout(pObj, pFanout, i) {
      int f = Abc_ObjId(pFanout);
      if (Abc_ObjIsNode(pFanout) && !inTfo_[f]) {
        inTfo_[f] = 1;
        tfo_.push_back(f);
      }
    }
  }

  // POs that may see the roots.
  drivers_.clear();
  Abc_Obj_t* pObj;
  int i;
  Abc_NtkForEachPo(pNtk_, pObj, i) {
    int d = Abc_ObjFaninId0(pObj);
    if (inTfo_[d] && !isDriver_[d]) {
      isDriver_[d] = 1;
      drivers_.push_back(d);
    }
  }

  // Region of C': the TFO nodes on the way from the drivers back to V.
  region_.clear();
  stack_.clear();
  for (size_t j = 0; j < drivers_.size(); ++j) {
    int d = drivers_[j];
    if (rootIdx_[d] < 0 && regionIdx_[d] == -1) {
      regionIdx_[d] = 0;
      stack_.push_back(d);
    }
  }
  while (!stack_.empty()) {
    int x = stack_.back();
    stack_.pop_back();
    region_.push_back(x);
    pObj = Abc_NtkObj(pNtk_, x);
    Abc_Obj_t* pFanin;
    Abc_ObjForEachFanin(pObj, pFanin, i) {
      int f = Abc_ObjId(pFanin);
      if (inTfo_[f] && rootIdx_[f] < 0 && regionIdx_[f] == -1) {
        regionIdx_[f] = 0;
        stack_.push_back(f);
      }
    }
  }
  std::sort(region_.begin(), region_.end());
  for (size_t j = 0; j < region_.size(); ++j) {
    regionIdx_[region_[j]] = (int)j;
  }

  rootMask_.resize(m_);
  for (int j = 0; j < m_; ++j) {
    rootMask_[j] = 0;
    for (int c = 0; c < (1 << m_); ++c) {
      if ((c >> (m_ - 1 - j)) & 1) {
        rootMask_[j] |= 1u << c;
      }
    }
  }
}

void FlexEngine::SimulateCut(std::vector<char>& produced,
                             std::vector<unsigned>& ok,
                             std::vector<unsigned>& bad) {
  const std::vector<int>& roots = *roots_;
  const std::vector<int>& leaves = *leaves_;
  std::vector<int> uOf(64 * kWords);
  for (int w = 0; w < kWords; ++w) {
    for (int b = 0; b < 64; ++b) {
      int u = 0, c = 0;
      for (int j = 0; j < n_; ++j) {
        u = (u << 1) | (int)((sim_[(size_t)leaves[j] * kWords + w] >> b) & 1);
      }
      for (int j = 0; j < m_; ++j) {
        c = (c << 1) | (int)((sim_[(size_t)roots[j] * kWords + w] >> b) & 1);
      }
      uOf[w * 64 + b] = u;
      produced[u] = 1;
      ok[u] |= 1u << c;  // the original root value is always allowed
    }
  }

  // Force the roots to each c in turn and see which POs change.
  regionSim_.resize(region_.size() * kWords);
  std::vector<uint64_t> rootWord(m_);
  for (int c = 0; c < (1 << m_); ++c) {
    for (int j = 0; j < m_; ++j) {
      rootWord[j] = ((c >> (m_ - 1 - j)) & 1) ? ~(uint64_t)0 : 0;
    }
    for (size_t r = 0; r < region_.size(); ++r) {
      Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, region_[r]);
      int f[2] = {Abc_ObjFaninId0(pObj), Abc_ObjFaninId1(pObj)};
      uint64_t cm[2] = {Abc_ObjFaninC0(pObj) ? ~(uint64_t)0 : 0,
                        Abc_ObjFaninC1(pObj) ? ~(uint64_t)0 : 0};
      uint64_t* out = &regionSim_[r * kWords];
      for (int w = 0; w < kWords; ++w) {
        uint64_t v[2];
        for (int s = 0; s < 2; ++s) {
          if (rootIdx_[f[s]] >= 0) {
            v[s] = rootWord[rootIdx_[f[s]]];
          } else if (regionIdx_[f[s]] >= 0) {
            v[s] = regionSim_[(size_t)regionIdx_[f[s]] * kWords + w];
          } else {
            v[s] = sim_[(size_t)f[s] * kWords + w];
          }
          v[s] ^= cm[s];
        }
        out[w] = v[0] & v[1];
      }
    }
    for (int w = 0; w < kWords; ++w) {
      uint64_t diff = 0;
      for (size_t j = 0; j < drivers_.size(); ++j) {
        int d = drivers_[j];
        uint64_t forced = rootIdx_[d] >= 0
                              ? rootWord[rootIdx_[d]]
                              : regionSim_[(size_t)regionIdx_[d] * kWords + w];
        diff |= sim_[(size_t)d * kWords + w] ^ forced;
      }
      while (diff) {
        int b = __builtin_ctzll(diff);
        diff &= diff - 1;
        bad[uOf[w * 64 + b]] |= 1u << c;
      }
    }
  }
}

// A solver holding copy C for the leaves and the roots.
void FlexEngine::StartSolver() {
  if (sat_) {
    return;
  }
  sat_ = new Sat();
  nVars_ = 0;
  fMiter_ = 0;
  for (int j = 0; j < n_; ++j) {
    EncodeC((*leaves_)[j]);
  }
  for (int j = 0; j < m_; ++j) {
    EncodeC((*roots_)[j]);
  }
}

// Adds node id and its transitive fanin to copy C.
void FlexEngine::EncodeC(int id) {
  if (varC_[id] >= 0) {
    return;
  }
  list_.clear();
  stack_.clear();
  stack_.push_back(id);
  varC_[id] = -2;
  while (!stack_.empty()) {
    int x = stack_.back();
    stack_.pop_back();
    list_.push_back(x);
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, x);
    Abc_Obj_t* pFanin;
    int i;
    Abc_ObjForEachFanin(pObj, pFanin, i) {
      int f = Abc_ObjId(pFanin);
      if (varC_[f] == -1) {
        varC_[f] = -2;
        stack_.push_back(f);
      }
    }
  }
  std::sort(list_.begin(), list_.end());  // topological
  for (size_t j = 0; j < list_.size(); ++j) {
    varC_[list_[j]] = nVars_++;
    varCUsed_.push_back(list_[j]);
  }
  sat_->SetNVars(nVars_);
  for (size_t j = 0; j < list_.size(); ++j) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, list_[j]);
    if (Abc_AigNodeIsConst(pObj)) {
      sat_->AddConst1(varC_[list_[j]]);
    } else if (Abc_ObjIsNode(pObj)) {
      sat_->AddAnd(varC_[list_[j]], varC_[Abc_ObjFaninId0(pObj)],
                   varC_[Abc_ObjFaninId1(pObj)], Abc_ObjFaninC0(pObj),
                   Abc_ObjFaninC1(pObj));
    }
  }
}

// Adds the rest of the miter: the fanin cones of the drivers, p, C', the
// XORs and mu.
void FlexEngine::BuildMiter() {
  StartSolver();
  if (fMiter_) {
    return;
  }
  fMiter_ = 1;
  for (size_t j = 0; j < drivers_.size(); ++j) {
    EncodeC(drivers_[j]);
  }
  varRoot_.resize(m_);
  for (int j = 0; j < m_; ++j) {
    varRoot_[j] = nVars_++;
  }
  varP_.resize(region_.size());
  for (size_t j = 0; j < region_.size(); ++j) {
    varP_[j] = nVars_++;
  }
  int firstXor = nVars_;
  nVars_ += (int)drivers_.size();
  varMu_ = nVars_++;
  sat_->SetNVars(nVars_);

  // Copy C'.
  for (size_t j = 0; j < region_.size(); ++j) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, region_[j]);
    sat_->AddAnd(varP_[j], CopyVar(Abc_ObjFaninId0(pObj)),
                 CopyVar(Abc_ObjFaninId1(pObj)), Abc_ObjFaninC0(pObj),
                 Abc_ObjFaninC1(pObj));
  }
  // XOR of each PO pair (the PO complement cancels out) and mu = OR of them.
  std::vector<int> orLits(1, Abc_Var2Lit(varMu_, 1));
  for (size_t j = 0; j < drivers_.size(); ++j) {
    int x = firstXor + (int)j;
    sat_->AddXor(x, varC_[drivers_[j]], CopyVar(drivers_[j]));
    orLits.push_back(Abc_Var2Lit(x, 0));
    int two[2] = {Abc_Var2Lit(varMu_, 0), Abc_Var2Lit(x, 1)};
    sat_->AddClause(two, 2);
  }
  sat_->AddClause(orLits.data(), (int)orLits.size());
  mask_.resize(region_.size());
}

void FlexEngine::FreeSolver() {
  delete sat_;
  sat_ = NULL;
  fMiter_ = 0;
  for (size_t j = 0; j < varCUsed_.size(); ++j) {
    varC_[varCUsed_[j]] = -1;
  }
  varCUsed_.clear();
}

void FlexEngine::Clear() {
  FreeSolver();
  for (int j = 0; j < m_; ++j) {
    rootIdx_[(*roots_)[j]] = -1;
  }
  for (size_t j = 0; j < tfo_.size(); ++j) {
    inTfo_[tfo_[j]] = 0;
  }
  for (size_t j = 0; j < region_.size(); ++j) {
    regionIdx_[region_[j]] = -1;
  }
  for (size_t j = 0; j < drivers_.size(); ++j) {
    isDriver_[drivers_[j]] = 0;
  }
}

int FlexEngine::CopyVar(int id) const {
  if (rootIdx_[id] >= 0) {
    return varRoot_[rootIdx_[id]];
  }
  return regionIdx_[id] >= 0 ? varP_[regionIdx_[id]] : varC_[id];
}

// The value of node id in C' for all root values at once (bit c = value when
// the roots are forced to c), under the current model.
unsigned FlexEngine::CopyMask(int id) const {
  if (rootIdx_[id] >= 0) {
    return rootMask_[rootIdx_[id]];
  }
  if (regionIdx_[id] >= 0) {
    return mask_[regionIdx_[id]];
  }
  return sat_->Value(varC_[id]) ? all_ : 0;
}

// Root values that change some PO under the PI assignment of the model.
unsigned FlexEngine::BadValues() {
  for (size_t j = 0; j < region_.size(); ++j) {
    Abc_Obj_t* pObj = Abc_NtkObj(pNtk_, region_[j]);
    unsigned a = CopyMask(Abc_ObjFaninId0(pObj));
    unsigned b = CopyMask(Abc_ObjFaninId1(pObj));
    if (Abc_ObjFaninC0(pObj)) a ^= all_;
    if (Abc_ObjFaninC1(pObj)) b ^= all_;
    mask_[j] = a & b;
  }
  unsigned bad = 0;
  for (size_t j = 0; j < drivers_.size(); ++j) {
    unsigned orig = sat_->Value(varC_[drivers_[j]]) ? all_ : 0;
    bad |= orig ^ CopyMask(drivers_[j]);
  }
  return bad;
}

void FlexEngine::Compute(const Lsv_KlCut_t& cut, std::vector<unsigned>& flex) {
  Prepare(cut);
  int nU = 1 << n_;
  std::vector<char> produced(nU, 0);
  std::vector<unsigned> ok(nU, 0), bad(nU, 0);
  if (fSimulate_) {
    SimulateCut(produced, ok, bad);
  }

  flex.assign(nU, 0);
  lits_.resize(n_ + m_ + 1);
  for (int u = 0; u < nU; ++u) {
    if (produced[u] && (ok[u] | bad[u]) == all_) {
      flex[u] = ok[u];  // decided by the simulation alone
      continue;
    }
    StartSolver();
    for (int j = 0; j < n_; ++j) {
      int bit = (u >> (n_ - 1 - j)) & 1;
      lits_[j] = Abc_Var2Lit(varC_[cut.leaves[j]], !bit);
    }
    // 1. Is u produced by some PI assignment?
    if (!produced[u]) {
      if (!sat_->Solve(lits_.data(), n_)) {
        flex[u] = all_;  // satisfiability don't care
        continue;
      }
      if (!fMiter_) {
        BuildMiter();  // the model must cover the whole miter
        sat_->Solve(lits_.data(), n_);
      }
      int orig = 0;
      for (int j = 0; j < m_; ++j) {
        if (sat_->Value(varC_[cut.roots[j]])) {
          orig |= 1 << (m_ - 1 - j);
        }
      }
      ok[u] |= 1u << orig;
      bad[u] |= BadValues();
    }
    // 2. For every undecided c: can forcing the roots to c change a PO?
    for (int c = 0; c < (1 << m_); ++c) {
      if (((ok[u] | bad[u]) >> c) & 1) {
        continue;
      }
      BuildMiter();
      for (int j = 0; j < m_; ++j) {
        int bit = (c >> (m_ - 1 - j)) & 1;
        lits_[n_ + j] = Abc_Var2Lit(varRoot_[j], !bit);
      }
      lits_[n_ + m_] = Abc_Var2Lit(varMu_, 0);
      if (sat_->Solve(lits_.data(), n_ + m_ + 1)) {
        bad[u] |= BadValues() | (1u << c);
      } else {
        ok[u] |= 1u << c;
      }
    }
    flex[u] = ok[u];
  }
  Clear();
}

}  // namespace

void Lsv_KlCutsFlex(Abc_Ntk_t* pNtk, const std::vector<Lsv_KlCut_t>& cuts,
                    std::vector<std::vector<unsigned> >& flex, int fSimulate) {
  FlexEngine engine(pNtk, fSimulate);
  flex.resize(cuts.size());
  for (size_t i = 0; i < cuts.size(); ++i) {
    engine.Compute(cuts[i], flex[i]);
  }
}
