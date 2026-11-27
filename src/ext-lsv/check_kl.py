#!/usr/bin/env python3
"""Check lsv_kl_flex against a brute-force oracle built from the PA2 spec.

The oracle shares no logic with the C++ code:
  * KL cuts: every root set V (|V| <= l) and every leaf set U (|U| <= k)
    drawn from the transitive fanin of V is tested against K1-K4. K3 uses
    the spec's primary wording: U \\ {u} must violate K2 for every leaf u.
  * Flexibility: Definition 4 evaluated by simulating every PI assignment,
    with and without forcing the roots.
The AIG (ABC ids, fanins, complement bits, POs) is recovered from
lsv_print_nodes plus the AIGER dump, reusing helpers from check_cuts.py.

Usage: check_kl.py [--count N] [--seed S]   (run from anywhere)
"""

import itertools
import os
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_cuts import ABC, blif, decode_unsigned, parse_stdout, sop  # noqa: E402


# ---------------------------------------------------------------- network


class Net:
    def __init__(self, pis, gates, pos):
        self.pis = pis            # ABC ids of the PIs
        self.gates = gates        # and id -> (f0, c0, f1, c1)
        self.pos = pos            # list of (driver id, complement)
        self.ands = sorted(gates)
        self.fanouts = {n: [] for n in [0] + pis + self.ands}
        for n, (f0, _, f1, _) in gates.items():
            self.fanouts[f0].append(n)
            self.fanouts[f1].append(n)
        self.po_drivers = {d for d, _ in pos}

    def fanins(self, n):
        f0, _, f1, _ = self.gates[n]
        return (f0, f1)

    def simulate(self, x, forced=None):
        """Values of all nodes and the PO tuple; forced maps root -> const."""
        val = {0: 1}
        for j, p in enumerate(self.pis):
            val[p] = (x >> (len(self.pis) - 1 - j)) & 1

        def read(n):
            return forced[n] if forced and n in forced else val[n]

        for n in self.ands:
            f0, c0, f1, c1 = self.gates[n]
            val[n] = (read(f0) ^ c0) & (read(f1) ^ c1)
        return val, tuple(read(d) ^ c for d, c in self.pos)


def parse_aiger_with_outputs(data):
    newline = data.index(b"\n")
    header = data[:newline].decode().split()
    if header[0] != "aig":
        raise SystemExit(f"expected binary aiger, got {header[0]}")
    _, n_i, n_l, n_o, n_a = map(int, header[1:6])
    if n_l:
        raise SystemExit("checker only supports combinational AIGs")
    rest = data[newline + 1:]
    idx = 0
    outputs = []
    for _ in range(n_o):
        end = rest.index(b"\n", idx)
        outputs.append(int(rest[idx:end].decode().split()[0]))
        idx = end + 1
    pos = 0
    ands = []
    for gate in range(n_a):
        lit = (n_i + 1 + gate) << 1
        delta1, pos = decode_unsigned(rest[idx:], pos)
        delta0, pos = decode_unsigned(rest[idx:], pos)
        lit1 = lit - delta1
        ands.append((lit1 - delta0, lit1))
    return n_i, outputs, ands


def build_net(print_nodes_text, aig_bytes):
    nodes, _, _ = parse_stdout(print_nodes_text)
    n_i, outputs, ands = parse_aiger_with_outputs(aig_bytes)
    # A strashed ABC network numbers const1 as 0 and the PIs 1..n in order.
    pis = list(range(1, n_i + 1))
    and_nodes = sorted(nodes, key=lambda n: n["id"])
    if len(and_nodes) != len(ands):
        raise SystemExit("AND count mismatch between ABC and AIGER")
    var_to_id = {0: 0}
    for j in range(n_i):
        var_to_id[j + 1] = pis[j]
    for g, node in enumerate(and_nodes):
        var_to_id[n_i + 1 + g] = node["id"]

    def decode(lit):
        var, compl = lit >> 1, lit & 1
        if var == 0:
            compl ^= 1  # AIGER literal 0 is false; ABC id 0 is const1
        return var_to_id[var], compl

    gates = {}
    for node, (lit0, lit1) in zip(and_nodes, ands):
        fans = dict(decode(lit) for lit in (lit0, lit1))
        ids = [fid for fid, _ in node["fanins"]]
        if sorted(ids) != sorted(fans):
            raise SystemExit(f"node {node['id']}: fanins disagree with AIGER")
        gates[node["id"]] = (ids[0], fans[ids[0]], ids[1], fans[ids[1]])
    return Net(pis, gates, [decode(lit) for lit in outputs])


# ----------------------------------------------------------------- oracle


def leaks(net, U, V):
    """True if some root reaches a PI without meeting U (K2 fails)."""
    stack, seen = list(V), set()
    while stack:
        n = stack.pop()
        if n in U or n in seen:
            continue
        seen.add(n)
        if n in net.pis:
            return True
        if n in net.gates:
            stack.extend(net.fanins(n))
    return False


def interior(net, U, V):
    """Nodes on a root-to-leaf path that stops at the first leaf."""
    stack, seen = list(V), set()
    while stack:
        n = stack.pop()
        if n in U or n in seen:
            continue
        seen.add(n)
        if n in net.gates:
            stack.extend(net.fanins(n))
    return {n for n in seen if n in net.gates and n not in V}


def is_kl_cut(net, U, V, k, l):
    if not (1 <= len(V) <= l and len(U) <= k):
        return False
    if U & V or not V <= set(net.ands):
        return False
    if leaks(net, U, V):                                   # K2
        return False
    if any(not leaks(net, U - {u}, V) for u in U):         # K3
        return False
    inner = interior(net, U, V)
    for w in inner:                                        # K4
        if w in net.po_drivers:
            return False
        if any(fo not in inner and fo not in V for fo in net.fanouts[w]):
            return False
    return True


def transitive_fanin(net, V):
    stack, seen = list(V), set()
    while stack:
        n = stack.pop()
        if n in seen:
            continue
        seen.add(n)
        if n in net.gates:
            stack.extend(net.fanins(n))
    return seen


def flexibility(net, U, V):
    n, m = len(U), len(V)
    base = [net.simulate(x) for x in range(1 << len(net.pis))]
    produced = {}
    for x, (val, _) in enumerate(base):
        u = 0
        for leaf in U:
            u = (u << 1) | val[leaf]
        produced.setdefault(u, []).append(x)
    masks = []
    for u in range(1 << n):
        mask = 0
        for c in range(1 << m):
            forced = {v: (c >> (m - 1 - j)) & 1 for j, v in enumerate(V)}
            if all(net.simulate(x, forced)[1] == base[x][1]
                   for x in produced.get(u, [])):
                mask |= 1 << c
        masks.append(mask)
    return masks


def oracle(net, k, l):
    """All KL cuts as {(V, U): (size, masks)}."""
    result = {}
    for m in range(1, l + 1):
        for V in itertools.combinations(net.ands, m):
            Vs = set(V)
            candidates = sorted(n for n in transitive_fanin(net, Vs)
                                if n not in Vs and n != 0)
            for r in range(0, k + 1):
                for U in itertools.combinations(candidates, r):
                    Us = set(U)
                    if is_kl_cut(net, Us, Vs, k, l):
                        size = len(V) + len(interior(net, Us, Vs))
                        result[(V, U)] = (size, flexibility(net, U, V))
    return result


def fmt(V, U, masks):
    return (" ".join(map(str, V)) + ": " + " ".join(map(str, U)) + ": "
            + " ".join("%X" % mk for mk in masks))


# ----------------------------------------------------------------- driver


def run_abc(blif_text, k, l):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "net.blif")
        aig = os.path.join(tmp, "net.aig")
        with open(path, "w") as f:
            f.write(blif_text)
        cmd = (f"read {path}; strash; write_aiger {aig}; lsv_print_nodes; "
               f"echo MARK_ALL; lsv_kl_flex -a {k} {l}; "
               f"echo MARK_MAX; lsv_kl_flex {k} {l}")
        proc = subprocess.run([ABC, "-c", cmd], capture_output=True, text=True)
        if proc.returncode != 0 or not os.path.exists(aig):
            raise SystemExit("abc failed\n" + proc.stdout + proc.stderr)
        with open(aig, "rb") as f:
            aig_bytes = f.read()
    # The banner echoes the command line, so match the markers at line start.
    head, rest = proc.stdout.split("\nMARK_ALL", 1)
    all_part, max_part = rest.split("\nMARK_MAX", 1)
    keep = lambda text: [ln.strip() for ln in text.splitlines() if ":" in ln]
    return head, aig_bytes, keep(all_part), keep(max_part)


def check_case(name, blif_text, k, l):
    head, aig_bytes, got_all, got_max = run_abc(blif_text, k, l)
    net = build_net(head, aig_bytes)
    cuts = oracle(net, k, l)
    exp_all = sorted(f"{fmt(V, U, mk)} | size {sz}"
                     for (V, U), (sz, mk) in cuts.items())
    best = max((sz for sz, _ in cuts.values()), default=0)
    exp_max = sorted(fmt(V, U, mk) for (V, U), (sz, mk) in cuts.items()
                     if sz == best)
    ok = True
    for label, got, exp in (("all", got_all, exp_all), ("max", got_max, exp_max)):
        if sorted(got) != exp:
            ok = False
            missing = sorted(set(exp) - set(got))
            extra = sorted(set(got) - set(exp))
            dup = len(got) != len(set(got))
            print(f"FAIL {name} k={k} l={l} [{label}]"
                  f"{' duplicates' if dup else ''}")
            for line in missing[:5]:
                print(f"  missing: {line}")
            for line in extra[:5]:
                print(f"  extra:   {line}")
    return ok, len(cuts)


FIG1 = blif("fig1", ["a", "b", "c"], ["z"], [
    sop("and", "a", "c", "n5"), sop("and", "b", "c", "n6"),
    sop("or", "n5", "n6", "z")])

FIG1_EXTRA_PO = blif("fig1po", ["a", "b", "c"], ["z", "n5"], [
    sop("and", "a", "c", "n5"), sop("and", "b", "c", "n6"),
    sop("or", "n5", "n6", "z")])

# POs driven by a root, by a PI, by a constant, and by complemented nodes.
ODD_POS = blif("oddpo", ["a", "b", "c", "d"], ["y0", "a", "one", "y2", "x"], [
    sop("and", "a", "b", "x"), sop("nand", "x", "c", "y0"),
    ".names one\n1\n", sop("xor", "x", "d", "y2")])

# A leaf above another leaf: r = (a&b&c) & a admits U = {a, a&b&c}.
STACKED = blif("stacked", ["a", "b", "c"], ["r"], [
    sop("and", "a", "b", "w"), sop("and", "w", "c", "t"),
    sop("and", "t", "a", "r")])


def random_blif(rng):
    n_pi = rng.randint(2, 5)
    pis = [f"p{i}" for i in range(n_pi)]
    signals, gates = list(pis), []
    for g in range(rng.randint(3, 7)):
        a, b = rng.sample(signals, 2) if len(signals) > 1 else (signals[0],) * 2
        name = f"g{g}"
        gates.append(sop(rng.choice(["and", "and", "nand", "or", "xor"]),
                         a, b, name))
        signals.append(name)
    pos = sorted(set(rng.sample(signals[n_pi:], rng.randint(1, 3))))
    return blif("rand", pis, pos, gates)


KL_SETTINGS = [(2, 1), (3, 2), (4, 2), (3, 3), (5, 2), (4, 3)]


def main():
    count, seed = 150, 1
    args = sys.argv[1:]
    while args:
        flag = args.pop(0)
        if flag == "--count":
            count = int(args.pop(0))
        elif flag == "--seed":
            seed = int(args.pop(0))
        else:
            raise SystemExit(__doc__)
    cases = [("fig1", FIG1), ("fig1_extra_po", FIG1_EXTRA_PO),
             ("odd_pos", ODD_POS), ("stacked", STACKED)]
    rng = random.Random(seed)
    cases += [(f"rand{i}", random_blif(rng)) for i in range(count)]
    failures = runs = total_cuts = 0
    for name, text in cases:
        for k, l in KL_SETTINGS:
            ok, n_cuts = check_case(name, text, k, l)
            runs += 1
            total_cuts += n_cuts
            failures += not ok
    print(f"{runs - failures}/{runs} runs passed "
          f"({len(cases)} circuits, {total_cuts} KL cuts checked, seed {seed})")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
