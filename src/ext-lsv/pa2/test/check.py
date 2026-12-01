#!/usr/bin/env python3
"""Tests for lsv_kl_flex. Run from the repository root after `make`.

  python3 src/ext-lsv/pa2/test/check.py fig1          # handout example
  python3 src/ext-lsv/pa2/test/check.py random -n 300 # vs. brute force
  python3 src/ext-lsv/pa2/test/check.py bench         # runtime on benchmarks
"""
import argparse
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LINE = re.compile(r"^\d+( \d+)*:( \d+)+:( [0-9A-F]+)+$")


def run_abc(abc, cmds, timeout=None):
    out = subprocess.run([abc, "-q", cmds], capture_output=True, text=True,
                         timeout=timeout).stdout
    return out


def kl_lines(abc, blif, cmd, k, l, timeout=None):
    out = run_abc(abc, f"read {blif}; strash; {cmd} {k} {l}", timeout)
    lines = [s.strip() for s in out.splitlines() if s.strip()]
    bad = [s for s in lines if not LINE.match(s)]
    return sorted(lines), bad


def test_fig1(abc):
    blif = os.path.join(HERE, "fig1.blif")
    with open(os.path.join(HERE, "fig1_expected.txt")) as f:
        expected = sorted(s.strip() for s in f if s.strip())
    got, bad = kl_lines(abc, blif, "lsv_kl_flex", 3, 2)
    if got == expected and not bad:
        print("fig1: PASS")
        return True
    print("fig1: FAIL\nexpected:\n  " + "\n  ".join(expected) +
          "\ngot:\n  " + "\n  ".join(got + bad))
    return False


GATES = {
    "and": ["11 1"], "or": ["1- 1", "-1 1"], "nand": ["0- 1", "-0 1"],
    "nor": ["00 1"], "xor": ["10 1", "01 1"], "xnor": ["00 1", "11 1"],
    "andn": ["10 1"],
}


def random_blif(rng, path):
    npi = rng.randint(2, 10)
    ngate = rng.randint(2, 8)
    sigs = [f"x{i}" for i in range(npi)]
    lines = [".model rnd", ".inputs " + " ".join(sigs)]
    body = []
    for g in range(ngate):
        name = f"g{g}"
        if rng.random() < 0.15 and len(sigs) >= 3:  # 3-input mux
            s, a, b = rng.sample(sigs, 3)
            body += [f".names {s} {a} {b} {name}", "11- 1", "0-1 1"]
        else:
            a, b = rng.sample(sigs, 2)
            body.append(f".names {a} {b} {name}")
            body += GATES[rng.choice(list(GATES))]
        sigs.append(name)
    gates = sigs[npi:]
    outs = []
    for o in range(rng.randint(1, 4)):
        r = rng.random()
        if r < 0.08:
            src = rng.choice(sigs[:npi])          # PO driven by a PI
        elif r < 0.12:
            src = "CONST"                         # constant PO
        else:
            src = rng.choice(gates[len(gates) // 2:] if rng.random() < 0.6
                             else gates)
        name = f"z{o}"
        if src == "CONST":
            body += [f".names {name}", "1"]
        else:
            inv = rng.random() < 0.3
            body += [f".names {src} {name}", "0 1" if inv else "1 1"]
        outs.append(name)
    lines.append(".outputs " + " ".join(outs))
    with open(path, "w") as f:
        f.write("\n".join(lines + body + [".end", ""]))


def combos(n, r):
    return sum(math.comb(n, i) for i in range(1, min(n, r) + 1))


def test_random(abc, n, seed):
    rng = random.Random(seed)
    tmp = tempfile.mkdtemp(prefix="klflex_")
    fails = runs = 0
    for t in range(n):
        blif = os.path.join(tmp, f"r{t}.blif")
        random_blif(rng, blif)
        stats = run_abc(abc, f"read {blif}; strash; print_stats")
        m = re.search(r"i/o =\s*(\d+)/\s*\d+.*and =\s*(\d+)", stats)
        if not m:
            continue
        npi, nand = int(m.group(1)), int(m.group(2))
        for _ in range(3):
            k, l = rng.randint(1, 6), rng.randint(1, 4)
            # Keep the brute force small.
            while combos(nand, l) * combos(nand + npi, k) > 3e6 and k > 1:
                k -= 1
            while combos(nand, l) * combos(nand + npi, k) > 3e6 and l > 1:
                l -= 1
            ref, _ = kl_lines(abc, blif, "lsv_kl_flex_bf", k, l, 120)
            # Also without the random simulation, so that every answer
            # comes from SAT.
            for cmd in ["lsv_kl_flex", "lsv_kl_flex -s"]:
                runs += 1
                got, bad = kl_lines(abc, blif, cmd, k, l, 120)
                if ref != got or bad:
                    fails += 1
                    print(f"FAIL {blif} {cmd} {k} {l}")
                    print("  only in brute force:", sorted(set(ref) - set(got)))
                    print("  only in", cmd + ":", sorted(set(got) - set(ref)))
                    if bad:
                        print("  malformed lines:", bad)
    print(f"random: {runs - fails}/{runs} PASS (circuits in {tmp})")
    return fails == 0


def test_bench(abc, cases):
    bench = os.path.join("lsv", "pa1", "benchmarks")
    for name, k, l in cases:
        blif = os.path.join(bench, name + ".blif")
        start = time.time()
        try:
            lines, bad = kl_lines(abc, blif, "lsv_kl_flex", k, l, 600)
            info = f"{len(lines)} max cuts" + (f", {len(bad)} BAD" if bad else "")
        except subprocess.TimeoutExpired:
            info = "TIMEOUT (> 10 min)"
        print(f"{name:10s} k={k} l={l}: {time.time() - start:7.2f} s  {info}")
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["fig1", "random", "bench", "all"])
    ap.add_argument("-n", type=int, default=200, help="random circuits")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--abc", default="./abc")
    args = ap.parse_args()
    if not os.path.exists(args.abc):
        sys.exit("run this from the repository root after `make`")
    ok = True
    if args.mode in ("fig1", "all"):
        ok &= test_fig1(args.abc)
    if args.mode in ("random", "all"):
        ok &= test_random(args.abc, args.n, args.seed)
    if args.mode in ("bench", "all"):
        cases = [(b, k, l) for b in ["router", "int2float", "adder"]
                 for k, l in [(3, 2), (4, 3), (6, 2), (6, 4)]]
        cases += [("mem_ctrl", 4, 2), ("log2", 4, 1), ("div", 4, 1),
                  ("square", 3, 2), ("square", 4, 2)]
        ok &= test_bench(args.abc, cases)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
