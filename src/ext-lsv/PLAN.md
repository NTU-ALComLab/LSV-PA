# PA2 plan: `lsv_kl_flex <k> <l>`

Spec: `pa2-1.pdf` (due 2026-12-01 23:59, push + PR >= 3h earlier).
Only files under `src/ext-lsv/` are graded.

## Repo workflow
- Student branch is `R15943178` (PA1 PR #1076 came from `shsunn:R15943178`).
- Develop in the private repo (`origin` = shsunn/LSV-PA-private). PA1 code is
  on its `master`. `A15921201` is an unrelated imported branch that happens to
  be the default; do not build on it.
- Local work happens on `pa2` (based on private `master`); the user merges it into
  `master`, pushes, pulls into the public fork branch `R15943178`, and opens
  the PR to NTU-ALComLab/LSV-PA `R15943178` near the deadline.
- Build: `make ABC_USE_NO_READLINE=1 -j16` (libreadline-dev is not installed).
- Explainer page: https://claude.ai/artifact/MPshztrxv2VhegH6FsCiJV

## Goal

Enumerate all KL cuts (U, V) with |U| <= k, |V| <= l, keep those of maximum
size |V| + |interior|, and print the flexibility relation A(u) of each as hex
masks.

## Approach

### Step 1: KL cut enumeration
1. Per-node cut enumeration (PA1 style), bottom-up in topological order:
   `cuts(n) = {{n}} U {A u B : A in cuts(f0), B in cuts(f1), |A u B| <= k}`.
   Claim: every irredundant cut of n appears here, and in a KL cut each root's
   "reached leaves" set is an irredundant cut of that root, so U is a union of
   per-root cuts (see "Why Step 1 is complete" below).
2. Pick 1..l roots (each root set built once, in a fixed order), one
   non-trivial cut per root, union the leaves; prune as soon as |U| > k or
   U meets V.
3. Verify each candidate exactly against K2-K4 with a traversal from V that
   stops at U (gives the interior); K3 = every leaf reached and has a PI path
   avoiding the other leaves; K4 = interior fanouts in interior U V, no PO.
4. Dedupe by (V, U); keep only the maximum size.
5. Branch-and-bound (maximum mode only): size(U, V) <= sum of
   |cone(v_i, C_i)| (AND nodes reachable from v_i without entering its cut).
   Roots sorted by largest cone, cuts by cone; stop a loop when the bound is
   strictly below the best size so far (ties are kept).

Why Step 1 is complete: if u in S_v (leaves reached from v) then the path
v -> u avoids U \ {u} and, by K3, u -> PI avoids U \ {u}; so S_v is an
irredundant cut of v, and irredundant cuts are produced by the merge rule by
induction on fanins.

### Step 2: flexibility by incremental SAT
1. Build a miter AIG manually with `Abc_AigAnd/Xor/Or` (not `Abc_NtkMiter`,
   which reorders PIs/POs):
   PIs = X then p_1..p_m; copy C = original; copy C' = original with v_j
   replaced by p_j (strash shares logic outside TFO(V));
   POs = mu = OR_i (Z_i XOR Z'_i), then u_1..u_n of copy C.
2. `Abc_NtkToDar` -> `Cnf_Derive(pAig, nPOs)` (no PO asserted) ->
   `Cnf_DataWriteIntoSolver`.
3. For each u: solve(U=u). UNSAT -> mask = all ones (SDC).
   Else for each c: solve(U=u, p=c, mu=1). UNSAT -> c in A(u) (ODC).
   All questions are assumptions on one solver (incremental SAT, lecture 06).

### Testing
- Fig. 1 example from the PDF (expected output is in the spec).
- `check_kl.py`: brute-force oracle (U/V subsets straight from K1-K4, A(u)
  by exhaustive simulation) on Fig. 1 variants and random circuits.
- Larger circuits: maximum-mode output must equal the maximum-size lines of
  the unpruned `-a` output (router 4 2, router 6 2, int2float 6 2 agree).
- Runtime: `lsv_kl_flex -v` prints phase times and counters.

## Done
- [x] Step 1 (`lsvKl.cpp`): matches the spec's 11-cut table.
- [x] Step 2 (`lsvFlex.cpp`): matches the spec output; `test/run_fig1.sh`.
- [x] Oracle `check_kl.py`: 300 random circuits pass; mutation-tested
      (disabling the K3 or K4 check fails about half the runs).
- [x] Codex review of steps 1-2 (topological order, 64-bit stamps, k/l
      bounds).
- [x] Branch-and-bound. Search time, k=6:
      int2float l=3 24.6 s -> 0.1 s; adder l=3 11 s -> 3.4 s;
      router l=3 > 60 s -> 13 s; router l=4 73 s; adder l=4 18 s.
      Step 2 (SAT) is never the bottleneck.

## Official checks
- `sh src/ext-lsv/test/run_fig1.sh` (spec example)
- `python3 src/ext-lsv/check_kl.py --count 150` (oracle)

## Next
- [ ] Large PA1 benchmarks (div, log2, sqrt, square: 2-3e4 ANDs) still time
      out for l >= 2. The best size there is about 8 while most roots have
      cones of 5-7, so the cone bound prunes nothing; it ignores K4 (nodes
      with outside fanouts cannot be interior). A K4-aware bound or a
      region-growing search would be needed. Decide whether it is worth it.
- [ ] Merge `pa2` into `master` (user pushes and opens the PR).

## Open questions
- Resolved: interior when a leaf sits above another leaf (e.g. r = t & a,
  t = w & c, w = a & b, U = {t, a}). The K4 sentence "on some path from a
  root to a leaf" could be read as allowing the path to pass another leaf,
  but the spec uses "path" up to the first leaf everywhere else (K3: "touches
  no remaining leaf"), and section 1.4 defines the interior as the nodes a
  traversal from V that stops at U visits, calling that a correct method.
  So w is not interior and the cut is valid (size 1). The other reading
  changes the maximum cuts in about 2% of random oracle runs, so keep
  following section 1.4. Fig. 1 cannot tell the two apart.
- Constant PO drivers are handled; constant leaves never occur after strash.
