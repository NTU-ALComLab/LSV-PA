# PA2: maximum KL cuts and flexibility

Build from the repository root with `make -j4`, then restart `./abc` to load
the new command. All implementation changes are under `src/ext-lsv/`.

```text
read src/ext-lsv/tests/kl_sample.blif
strash
lsv_kl_flex 3 2
```

Expected output (the example in `pa2-1.pdf`):

```text
7: 1 2 3: 2 2 2 1 2 1 2 1
5 7: 1 2 3: A A A 5 A 5 A 5
6 7: 1 2 3: A A A 5 A 5 A 5
```

Line order is irrelevant. `k` must be 2 through 6 and `l` must be 1 through 4.
The current network must be a combinational, structurally hashed AIG.
No result lines are printed when there are no KL cuts.

## Implementation

`lsvKlFlex.cpp` defines a custom `KlLeaves` structure with at most six sorted
node IDs and its own merge, membership, and subset operations. A topological
traversal computes each node's single-root cuts. ABC's general graph traversal
and SAT APIs are used; no ABC cut enumeration, cut truth table, or cut BDD
construction APIs are used.

The enumerator combines cuts of up to `l` distinct AND roots, rejects unions
with more than `k` leaves or any root in the leaf set, and removes duplicates
and dominated leaf sets. This pruning preserves every minimal final cut:
if a partial leaf set has a proper subset that already cuts the same roots,
using that subset either produces the same final union with later roots or
shows that the final union had a redundant leaf.

Each candidate is checked against the four conditions in the assignment:

1. K1: root/leaf bounds and disjointness are checked while combining cuts.
2. K2: traverse from all roots toward PIs, stopping at leaves. Reaching an
   unblocked PI rejects the candidate. Every visited AND is a root or interior.
3. K3: every leaf must be reached before another leaf, and must itself have
   a path to a PI avoiding the other leaves. Both halves of this witness path
   are necessary; merely reaching a leaf does not establish minimality.
4. K4: every fanout of each interior node must remain inside the visited
   AND region. A PO fanout rejects the cut unless its driver is a root.

The size is the number of visited ANDs, including roots exactly once. Only
candidates attaining the global maximum size are retained for flexibility.
Nested roots and disconnected groups of roots are both supported.

## Flexibility

One incremental SAT instance is built per distinct maximum root set and
reused for all its leaf sets. The implementation writes its own Tseitin CNF
using general `sat_solver` operations:

- Encode the original network and a copy sharing the original PI variables.
- Give every root in the forced copy an independent variable. Its original
  gate equation is omitted in that copy, even when another root precedes it.
- Share unaffected gates and encode new gates downstream of changed roots.
- XOR corresponding POs, then encode their OR as the mismatch variable.

For each leaf value `u`, first solve with the original leaves fixed to `u`.
If this is UNSAT, `u` is unreachable and all root values are allowed. Otherwise,
for each root value `c`, solve under `U=u`, forced roots `=c`, and mismatch `=1`.
UNSAT means no PI assignment can expose the change, so bit `c` is set.
SAT means a counterexample exists, so bit `c` is cleared.

Leaf and root IDs are ascending, with the first node being the most significant
bit of its assignment index. A mask has at most 16 bits and is printed as
uppercase hexadecimal without a prefix or leading zeros. The original network's
functions, IDs, PI order and PO order are preserved.

The search is exhaustive. Runtime grows with the number of feasible partial
root/leaf combinations; there is no arbitrary cut-count limit or SAT conflict
limit that could silently discard results. Large bonus circuits may therefore
take longer than regular cases.

## Verification

```sh
python3 src/ext-lsv/tests/test_kl_flex.py --abc ./abc
```

The test independently enumerates arbitrary root and leaf subsets and evaluates
all PI assignments on small AIGs exported by ABC. It checks all maximum cuts,
every flexibility mask, duplicate-free formatting, and preservation of the
original network. Cases include the PDF example across all parameter bounds,
nested roots, interior nodes driving POs, four roots, six leaves, unreachable
leaf values, complemented edges/POs, constant and PI-only circuits, random
networks, and networks processed by `balance; rewrite`. It also checks invalid
arguments and rejection of sequential networks.
