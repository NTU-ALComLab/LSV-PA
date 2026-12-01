#include "lsvKlFlex.h"

#include "base/abc/abc.h"
#include "sat/bsat/satSolver.h"

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <initializer_list>
#include <memory>
#include <vector>

ABC_NAMESPACE_IMPL_START

namespace {

// Custom cut representation and operations; no ABC cut package is used.
struct KlLeaves {
  int count = 0;
  std::array<int, 6> ids{};

  explicit KlLeaves(int id) : count(1) { ids[0] = id; }
  KlLeaves() = default;

  bool operator<(const KlLeaves& other) const {
    return std::lexicographical_compare(ids.begin(), ids.begin() + count,
                                        other.ids.begin(),
                                        other.ids.begin() + other.count);
  }

  bool Contains(int id) const {
    for (int i = 0; i < count; ++i)
      if (ids[i] == id) return true;
    return false;
  }

  bool SubsetOf(const KlLeaves& other) const {
    int a = 0, b = 0;
    while (a < count && b < other.count) {
      if (ids[a] == other.ids[b]) ++a, ++b;
      else if (ids[a] > other.ids[b]) ++b;
      else return false;
    }
    return a == count;
  }

  bool Merge(const KlLeaves& other, int k, KlLeaves* result) const {
    result->count = 0;
    int a = 0, b = 0;
    while (a < count || b < other.count) {
      int id;
      if (b == other.count || (a < count && ids[a] < other.ids[b])) {
        id = ids[a++];
      } else if (a == count || other.ids[b] < ids[a]) {
        id = other.ids[b++];
      } else {
        id = ids[a++];
        ++b;
      }
      if (result->count == k) return false;
      result->ids[result->count++] = id;
    }
    return true;
  }
};

using KlLeafList = std::vector<KlLeaves>;

// A proper superset of another cut can never be necessary for a minimal KL
// leaf set. This also removes duplicates during the single-root DP.
void KlAddMinimal(KlLeafList* cuts, const KlLeaves& candidate) {
  for (const KlLeaves& old : *cuts)
    if (old.SubsetOf(candidate)) return;
  cuts->erase(std::remove_if(cuts->begin(), cuts->end(),
                            [&](const KlLeaves& old) {
                              return candidate.SubsetOf(old);
                            }), cuts->end());
  cuts->push_back(candidate);
}

struct KlCut {
  std::vector<int> roots;
  KlLeaves leaves;
};

class KlEnumerator {
 public:
  KlEnumerator(Abc_Ntk_t* network, int k, int l)
      : network_(network), k_(k), l_(l),
        single_(Abc_NtkObjNumMax(network)),
        blocked_(single_.size(), 0), visited_(single_.size(), 0),
        is_root_(single_.size(), 0), path_memo_(single_.size(), -1) {
    Abc_Obj_t* node;
    int i;
    Abc_NtkForEachNode(network_, node, i) {
      nodes_.push_back(Abc_ObjId(node));
    }
    // Use a real topological order: ABC object IDs need not be topological
    // after transformations such as rewriting or balancing.
    Vec_Ptr_t* order = Abc_NtkDfs(network_, 1);
    Vec_PtrForEachEntry(Abc_Obj_t*, order, node, i) {
      topo_.push_back(Abc_ObjId(node));
    }
    Vec_PtrFree(order);
  }

  std::vector<KlCut> Run() {
    EnumerateSingleRoots();
    std::vector<int> roots;
    Extend(0, &roots, KlLeafList(1));
    std::sort(maximum_.begin(), maximum_.end(),
              [](const KlCut& a, const KlCut& b) {
                if (a.roots != b.roots) return a.roots < b.roots;
                return a.leaves < b.leaves;
              });
    return maximum_;
  }

  const std::vector<int>& TopologicalOrder() const { return topo_; }

 private:
  void EnumerateSingleRoots() {
    Abc_Obj_t* node;
    int i;
    Abc_NtkForEachPi(network_, node, i) {
      single_[Abc_ObjId(node)].push_back(KlLeaves(Abc_ObjId(node)));
    }
    // Constants do not have paths to PIs and therefore require no leaf.
    single_[Abc_ObjId(Abc_AigConst1(network_))].push_back(KlLeaves());
    for (int id : topo_) {
      node = Abc_NtkObj(network_, id);
      KlLeafList& cuts = single_[id];
      for (const KlLeaves& a : single_[Abc_ObjFaninId0(node)]) {
        for (const KlLeaves& b : single_[Abc_ObjFaninId1(node)]) {
          KlLeaves combined;
          if (a.Merge(b, k_, &combined)) KlAddMinimal(&cuts, combined);
        }
      }
      // Parents may stop at this node, even though a KL root itself cannot
      // be a leaf. Extend() filters such trivial cuts when choosing roots.
      KlAddMinimal(&cuts, KlLeaves(id));
    }
  }

  void Extend(int start, std::vector<int>* roots, const KlLeafList& unions) {
    if (static_cast<int>(roots->size()) == l_) return;
    for (int index = start; index < static_cast<int>(nodes_.size()); ++index) {
      const int root = nodes_[index];
      roots->push_back(root);
      KlLeafList next;
      for (const KlLeaves& previous : unions) {
        for (const KlLeaves& single : single_[root]) {
          KlLeaves combined;
          if (!previous.Merge(single, k_, &combined)) continue;
          bool disjoint = true;
          for (int selected : *roots)
            if (combined.Contains(selected)) disjoint = false;
          if (disjoint) KlAddMinimal(&next, combined);
        }
      }
      for (const KlLeaves& leaves : next) {
        const int size = Validate(*roots, leaves);
        if (size < 0 || size < maximum_size_) continue;
        if (size > maximum_size_) {
          maximum_size_ = size;
          maximum_.clear();
        }
        maximum_.push_back(KlCut{*roots, leaves});
      }
      if (!next.empty()) Extend(index + 1, roots, next);
      roots->pop_back();
    }
  }

  // Traversal stops only at leaves, including when a root is in the fanin
  // cone of another root. It collects exactly the roots plus the interior.
  bool Visit(int id) {
    if (blocked_[id]) {
      visited_[id] = 1;
      return true;
    }
    if (visited_[id]) return true;
    visited_[id] = 1;
    Abc_Obj_t* node = Abc_NtkObj(network_, id);
    if (Abc_ObjIsPi(node)) return false;
    if (Abc_AigNodeIsConst(node)) return true;
    inside_.push_back(id);
    return Visit(Abc_ObjFaninId0(node)) && Visit(Abc_ObjFaninId1(node));
  }

  bool PathToPi(int id) {
    if (blocked_[id]) return false;
    if (path_memo_[id] >= 0) return path_memo_[id] != 0;
    Abc_Obj_t* node = Abc_NtkObj(network_, id);
    bool open = false;
    if (Abc_ObjIsPi(node)) open = true;
    else if (Abc_ObjIsNode(node))
      open = PathToPi(Abc_ObjFaninId0(node)) ||
             PathToPi(Abc_ObjFaninId1(node));
    path_memo_[id] = open;
    return open;
  }

  int Validate(const std::vector<int>& roots, const KlLeaves& leaves) {
    std::fill(blocked_.begin(), blocked_.end(), 0);
    std::fill(visited_.begin(), visited_.end(), 0);
    std::fill(is_root_.begin(), is_root_.end(), 0);
    inside_.clear();
    for (int i = 0; i < leaves.count; ++i) blocked_[leaves.ids[i]] = 1;
    for (int root : roots) is_root_[root] = 1;
    for (int root : roots)
      if (!Visit(root)) return -1;  // K2

    // K3 needs both halves of a witness path: reach the leaf without crossing
    // another leaf, then continue to a PI without crossing another leaf.
    for (int i = 0; i < leaves.count; ++i) {
      const int leaf = leaves.ids[i];
      if (!visited_[leaf]) return -1;
      blocked_[leaf] = 0;
      std::fill(path_memo_.begin(), path_memo_.end(), -1);
      const bool necessary = PathToPi(leaf);
      blocked_[leaf] = 1;
      if (!necessary) return -1;
    }

    for (int id : inside_) {
      if (is_root_[id]) continue;
      Abc_Obj_t* fanout;
      int i;
      Abc_ObjForEachFanout(Abc_NtkObj(network_, id), fanout, i) {
        const int target = Abc_ObjId(fanout);
        if (!Abc_ObjIsNode(fanout) || !visited_[target] || blocked_[target])
          return -1;  // K4, including an interior node that drives a PO.
      }
    }
    return static_cast<int>(inside_.size());
  }

  Abc_Ntk_t* network_;
  int k_, l_;
  std::vector<int> nodes_, topo_, inside_;
  std::vector<KlLeafList> single_;
  std::vector<unsigned char> blocked_, visited_, is_root_;
  std::vector<int> path_memo_;
  int maximum_size_ = -1;
  std::vector<KlCut> maximum_;
};

// Direct Tseitin encoding of the original and forced copies. All PI variables
// are shared, and unaffected AND nodes share their original variables too.
// General SAT operations are sufficient; no ABC cut/CNF construction is used.
class KlFlexSat {
 public:
  KlFlexSat(Abc_Ntk_t* network, const std::vector<int>& topo,
            const std::vector<int>& roots)
      : solver_(sat_solver_new()), original_(Abc_NtkObjNumMax(network), -1),
        forced_(original_.size(), -1) {
    const int constant = Abc_ObjId(Abc_AigConst1(network));
    original_[constant] = forced_[constant] = NewLiteral();
    Add({original_[constant]});
    Abc_Obj_t* node;
    int i;
    Abc_NtkForEachPi(network, node, i) {
      const int id = Abc_ObjId(node);
      original_[id] = forced_[id] = NewLiteral();
    }
    for (int id : topo) {
      node = Abc_NtkObj(network, id);
      original_[id] = And(Edge(original_, node, 0), Edge(original_, node, 1));
    }
    for (int root : roots) {
      forced_[root] = NewLiteral();
      root_literals_.push_back(forced_[root]);
    }
    for (int id : topo) {
      if (forced_[id] >= 0) continue;  // Root overrides take precedence.
      node = Abc_NtkObj(network, id);
      const int a = Edge(forced_, node, 0), b = Edge(forced_, node, 1);
      if (a == Edge(original_, node, 0) && b == Edge(original_, node, 1))
        forced_[id] = original_[id];
      else
        forced_[id] = And(a, b);
    }

    std::vector<lit> differences;
    Abc_NtkForEachPo(network, node, i) {
      const int a = Edge(original_, node, 0), b = Edge(forced_, node, 0);
      if (a != b) differences.push_back(Xor(a, b));
    }
    mismatch_ = NewLiteral();
    for (lit difference : differences) Add({difference ^ 1, mismatch_});
    differences.push_back(mismatch_ ^ 1);
    AddVector(differences);  // mismatch iff at least one PO differs.
  }

  ~KlFlexSat() { sat_solver_delete(solver_); }
  KlFlexSat(const KlFlexSat&) = delete;
  KlFlexSat& operator=(const KlFlexSat&) = delete;

  bool Compute(const KlLeaves& leaves, std::vector<unsigned>* masks) {
    if (!valid_) return false;
    const unsigned root_count = root_literals_.size();
    const unsigned value_count = 1u << root_count;
    const unsigned full_mask = (1u << value_count) - 1u;
    masks->assign(1u << leaves.count, full_mask);
    for (unsigned u = 0; u < masks->size(); ++u) {
      std::vector<lit> assumptions;
      for (int i = 0; i < leaves.count; ++i) {
        const bool bit = (u >> (leaves.count - 1 - i)) & 1u;
        assumptions.push_back(original_[leaves.ids[i]] ^ !bit);
      }
      int status = Solve(&assumptions);
      if (status == l_Undef) return false;
      if (status == l_False) continue;  // Unreachable U: every c is allowed.
      const size_t leaf_end = assumptions.size();
      assumptions.push_back(mismatch_);
      for (unsigned c = 0; c < value_count; ++c) {
        assumptions.resize(leaf_end + 1);
        for (unsigned j = 0; j < root_count; ++j) {
          const bool bit = (c >> (root_count - 1 - j)) & 1u;
          assumptions.push_back(root_literals_[j] ^ !bit);
        }
        status = Solve(&assumptions);
        if (status == l_Undef) return false;
        if (status == l_True) (*masks)[u] &= ~(1u << c);
      }
    }
    return true;
  }

 private:
  int NewLiteral() { return Abc_Var2Lit(sat_solver_addvar(solver_), 0); }

  int Edge(const std::vector<int>& copy, Abc_Obj_t* node, int index) const {
    return copy[Abc_ObjFaninId(node, index)] ^ Abc_ObjFaninC(node, index);
  }

  void AddVector(std::vector<lit>& clause) {
    if (!sat_solver_addclause(solver_, clause.data(),
                              clause.data() + clause.size())) valid_ = false;
  }

  void Add(std::initializer_list<lit> literals) {
    std::vector<lit> clause(literals);
    AddVector(clause);
  }

  int And(int a, int b) {
    const int z = NewLiteral();
    Add({a ^ 1, b ^ 1, z});
    Add({a, z ^ 1});
    Add({b, z ^ 1});
    return z;
  }

  int Xor(int a, int b) {
    const int z = NewLiteral();
    Add({a, b, z ^ 1});
    Add({a ^ 1, b ^ 1, z ^ 1});
    Add({a, b ^ 1, z});
    Add({a ^ 1, b, z});
    return z;
  }

  int Solve(std::vector<lit>* assumptions) {
    return sat_solver_solve(solver_, assumptions->data(),
                            assumptions->data() + assumptions->size(),
                            0, 0, 0, 0);
  }

  sat_solver* solver_;
  std::vector<int> original_, forced_, root_literals_;
  int mismatch_ = -1;
  bool valid_ = true;
};

bool KlParseBound(const char* text, int minimum, int maximum, int* result) {
  char* end;
  errno = 0;
  const long value = std::strtol(text, &end, 10);
  if (errno || end == text || *end || value < minimum || value > maximum)
    return false;
  *result = static_cast<int>(value);
  return true;
}

void KlPrint(const KlCut& cut, const std::vector<unsigned>& masks) {
  for (size_t i = 0; i < cut.roots.size(); ++i)
    Abc_Print(1, "%s%d", i ? " " : "", cut.roots[i]);
  Abc_Print(1, ":");
  for (int i = 0; i < cut.leaves.count; ++i)
    Abc_Print(1, " %d", cut.leaves.ids[i]);
  Abc_Print(1, ":");
  for (unsigned mask : masks) Abc_Print(1, " %X", mask);
  Abc_Print(1, "\n");
}

}  // namespace

int Lsv_CommandKlFlex(Abc_Frame_t* frame, int argc, char** argv) {
  int k, l;
  if (argc != 3 || !KlParseBound(argv[1], 2, 6, &k) ||
      !KlParseBound(argv[2], 1, 4, &l)) {
    Abc_Print(-2, "usage: lsv_kl_flex <k> <l>\n");
    Abc_Print(-2, "       2 <= k <= 6, 1 <= l <= 4\n");
    return 1;
  }
  Abc_Ntk_t* network = Abc_FrameReadNtk(frame);
  if (!network) {
    Abc_Print(-1, "Empty network.\n");
    return 1;
  }
  if (!Abc_NtkIsStrash(network) || !Abc_NtkIsComb(network) ||
      Abc_NtkBoxNum(network) != 0) {
    Abc_Print(-1, "A combinational structurally hashed AIG is required. Run strash first.\n");
    return 1;
  }

  KlEnumerator enumerator(network, k, l);
  const std::vector<KlCut> cuts = enumerator.Run();
  std::vector<int> previous_roots;
  std::unique_ptr<KlFlexSat> solver;
  for (const KlCut& cut : cuts) {
    if (cut.roots != previous_roots) {
      solver.reset(new KlFlexSat(network, enumerator.TopologicalOrder(), cut.roots));
      previous_roots = cut.roots;
    }
    std::vector<unsigned> masks;
    if (!solver->Compute(cut.leaves, &masks)) {
      Abc_Print(-1, "SAT solving did not complete.\n");
      return 1;
    }
    KlPrint(cut, masks);
  }
  return 0;
}

ABC_NAMESPACE_IMPL_END
