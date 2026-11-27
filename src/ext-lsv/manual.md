# PA2 — maximum KL cuts and flexibility

`lsv_kl_flex k l` prints every largest fanout-free region of a combinational AIG with at most `k` leaves and `l` roots. “Largest” counts the distinct AND gates in the region, including the roots. The course test range is `2 ≤ k ≤ 6` and `1 ≤ l ≤ 4`. The command also accepts `k = 1`.

## Build and run

Run the following from the `LSV-PA` repository. The default build includes the SAT solver. The command uses ABC object IDs from the network after `strash`.

```bash
make -j4
./abc -s -c 'read lsv/pa1/example.blif; strash; lsv_kl_flex 3 2'
```

For this repository fixture the three output lines are shown below. Ties can appear in any order. The PA2 handout uses a different example circuit, which the independent checker also tests.

```text
7: 1 2 3: 1 1 1 1 2 2 1 1
5 7: 1 2 3: 5 5 5 5 A A 5 5
6 7: 1 2 3: 5 5 5 5 A A 5 5
```

Read a line as `roots: leaves: masks`. IDs increase within each list. Masks follow leaf assignments in binary order, with the smallest-ID leaf as the most significant bit. Bit `c` of a mask is set if forcing the roots to the binary vector `c` preserves every primary output for every input assignment producing that row. For two roots, hexadecimal `5` allows `00` and `10`. An unreachable leaf assignment allows every root vector. A circuit with no feasible cut prints zero result lines.

## Check correctness

```bash
python3 src/ext-lsv/tests/verify_kl_flex.py --random-cases 76
python3 src/ext-lsv/tests/verify_kl_scale.py --length 2048
```

The first checker enumerates root and leaf subsets on small circuits, tests the four structural conditions using explicit paths, and simulates every primary-input and forced-root assignment. It checks all 20 assignment parameter pairs, including the order and spelling of every mask. The recorded run matched 4,281 maximum-cut lines across 1,640 circuit/parameter combinations. The existing PA1 regression suite also passed all 2,829 cut evaluations after the shared enumeration change. It also tests the handout's three lines and a 70-PI circuit.

The second checker generates four logic chains that share six PIs. With 2,048 ANDs per chain, the entire 8,192-AND network is a feasible region. A maximum must therefore contain every AND. The four PO drivers must all be roots, and the six PIs must all be leaves. For each of the 64 input rows exactly one forced vector preserves those four outputs. The checker derives that vector independently and compares the entire output with its single expected line. Use `--keep /tmp/pa2-chains` to retain the AIG and expected line.

## How the implementation works

1. **Single-root enumeration.** The existing PA1 traversal combines cuts of the two fanins in topological order. PA2 retains inclusion-minimal boundaries before propagation. Shrinking a child boundary can only shrink its union with the other child boundary, so every inclusion-minimal parent boundary survives. PA1's visitor retains its existing cut lists.
2. **Multi-root search.** The search joins single-root cones at maximal roots and counts shared ANDs once. It checks disjointness of the body and boundary, reachability of the leaves, and whether another set of leaves blocks all paths below a leaf. For every valid region, each node with an external fanout, including a PO, is a required root. Other interior nodes can become additional roots up to the limit. This recovers nested roots and tied answers.
3. **Search bounds.** Large cones establish an initial lower bound. An index keyed by a single leaf and cone leaf count finds possible partners. A 64-bit signature rejects unions that certainly exceed `k`. Collisions trigger an exact ID check. When all leaf slots are occupied, forward propagation from those leaves bounds the entire remaining region. An escaping fanout that cannot be covered with the available leaves forces its predecessor to be a root, reducing the budget for further maximal roots. Size bounds use strict inequality when dropping a branch so ties survive.
4. **Flexibility masks.** For each maximum cut, the PA1 truth-table evaluator gives the original root vector for each leaf row. That vector is always allowed. Word-parallel simulation of 512 deterministic PI patterns clears a bit only when an actual primary-output mismatch witnesses it. The incremental SAT miter checks every other unresolved pair with assumptions on the original leaves and forced roots. The two copies share primary inputs and logic outside the roots' fanout. SAT supplies a counterexample, and UNSAT certifies that the bit stays set.

The command is registered in [lsvCmd.cpp](lsvCmd.cpp). The shared single-root enumerator and truth-table evaluator are in [lsvCut.cpp](lsvCut.cpp). The PA2 search and SAT encoding are in [lsvKlFlex.cpp](lsvKlFlex.cpp).

## Scalability measurements

Local runs on 2026-11-27 used the same course inputs and ABC commands for the original implementation (commit `44084cbb5`) and the revised implementation. The table gives end-to-end CPU seconds, including reading, strashing, search, SAT and printing. Memory is BenchExec peak cgroup usage in decimal MB. Each matched pair used the same logical CPU with a 1,500 MB ceiling.

| Circuit | ANDs | k, l | Original CPU s / MB | Revised CPU s / MB | Verification |
|---|---:|---:|---:|---:|---|
| ctrl | 174 | 6, 4 | 13.02 / 9.3 | 8.53 / 4.7 | Same maximum and all masks |
| i10 | 2,675 | 4, 2 | 0.085 / 22.0 | 0.037 / 9.8 | Same maximum and all masks |
| div | 28,737 | 4, 1 | 0.20 / 45.4 | 0.28 / 60.1 | Same maximum and all masks |
| log2 | 30,924 | 4, 1 | 3.63 / 68.8 | 0.53 / 85.0 | Same four maxima and all masks |
| sqrt | 24,618 | 4, 1 | 30 s CPU limit | 30 s CPU limit | Both incomplete |
| square | 18,484 | 6, 4 | 45 s screen / 619.5 | 600 s CPU limit / 364.5 | Both incomplete |
| Four chains | 1,024 | 6, 4 | Memory limit | 0.032 / 6.9 | Exact analytical answer |
| Four chains | 4,096 | 6, 4 | Memory limit | 0.073 / 22.3 | Exact analytical answer |
| Four chains | 8,192 | 6, 4 | Memory limit | 0.18 / 63.1 | Exact analytical answer |

The large arithmetic circuits come from the course's PA1 benchmark directory. The four-chain family tests growth at fixed six-input support and four directly observable roots. The arithmetic circuits can have many incomparable cones, correlated leaf values and expensive output-equivalence proofs. AND count alone is a poor predictor of runtime. The revised implementation also has overhead on easy cases such as `div 4 1`.

A diagnostic run on `square 6 4` (18,484 ANDs) found 1,602,076 inclusion-minimal single-root cones in 4.26 CPU seconds and finished structural search with 37 winning regions at 15.06 CPU seconds. Those 37 are regions before optional roots are expanded. This trace used the revised structural search and the original SAT routine. Both that version and the final simulation-assisted version reached the full 600-second limit. Faster enumeration alone does not resolve the SAT cost on this input. Partial output from a timed-out run is incomplete.

The machine was an Intel Core 7 240H with BenchExec 3.35-dev. BenchExec enforced CPU and memory limits in delegated systemd user scopes. ABC used one pinned logical CPU per run. The full stress test used 600 CPU seconds and a 605-second wall guard. Other screens used shorter budgets. Comparative values above are single trials. BenchExec reported host thermal throttling or system swap activity on some trials, and some independent runs overlapped on distinct physical cores. Treat timings as local observations. The checks compare complete output multisets and require the completion marker before accepting a result.

## Reproduce a timed run

For a quick local check with GNU time and a wall deadline, use the commands below. The summary reports wall, user CPU and system CPU seconds, then peak RSS in KiB. The completion marker must appear on its own line after the result rows. ABC also echoes the command string in its banner.

```bash
/usr/bin/time -f 'wall=%e user=%U sys=%S peak_RSS_KiB=%M' \
  timeout -k 2s 600s ./abc -s -c \
  'read lsv/pa1/benchmarks/square.blif; strash; print_stats; lsv_kl_flex 6 4; echo PA2_FINISHED' \
  > /tmp/pa2-square.log
grep -x 'PA2_FINISHED *' /tmp/pa2-square.log
```

For the measured CPU and memory limits, run the local BenchExec checkout from the repository root. Choose a CPU in the affinity list reported by `taskset -pc $$`. This example uses logical CPU 6. BenchExec writes the command output to the log and the measurements to standard output.

```bash
systemd-run --user --scope --slice=benchexec -p Delegate=yes \
  ../../benchexec/bin/runexec --no-container --timelimit 600 \
  --walltimelimit 605 --memlimit 1500MB --output /tmp/pa2-square-benchexec.log \
  -- taskset -c 6 ./abc -s -c \
  'read lsv/pa1/benchmarks/square.blif; strash; print_stats; lsv_kl_flex 6 4; echo PA2_FINISHED'
```

The local evidence directory contains the original and revised binary snapshots (named `abc-baseline` and `abc-witness`), input and binary hashes, generated circuits and expected outputs, exact commands, native metrics, warnings and ABC logs. Its summary includes wall time, peak bytes, termination reason, printed row count and a digest of the complete sorted rows. [Run evidence](../../../pa2-scale-20261127-7W8veP/) · [Measurements](../../../pa2-scale-20261127-7W8veP/results.tsv)

## Research behind the choices

Martinello et al. describe input/output bounded cuts, irredundant single-root cuts and signatures for screening candidate boundaries. PA2 uses its own exact join and the handout's minimality and fanout rules. [KL-Cuts, DATE 2010](https://past.date-conference.com/proceedings-archive/2010/DATE10/PDFFILES/06.7_3.PDF)

Cho et al. demonstrate that keeping a small set of priority cuts makes LUT mapping scale. A fixed per-node quota can remove a tied PA2 maximum, so this implementation uses only proven bounds to discard candidates. [Efficient FPGA Mapping using Priority Cuts](https://people.eecs.berkeley.edu/~alanmi/publications/2007/fpga07_fast.pdf)

Lee et al. use circuit simulation to reduce formal verification work. Here, simulated input patterns provide concrete counterexamples for individual mask bits. Every unclassified non-nominal bit receives an exact SAT check. The PA2 implementation was developed in this checkout from the assignment and these published ideas. [A Simulation-Guided Paradigm for Logic Synthesis and Verification](https://people.eecs.berkeley.edu/~alanmi/publications/2021/tcad21_sim.pdf)
