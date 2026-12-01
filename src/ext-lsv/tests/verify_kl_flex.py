#!/usr/bin/env python3
"""Compare PA2 to explicit root-to-PI paths and exhaustive PI simulation."""
import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]


def abc(binary, commands):
    run = subprocess.run([binary, "-s", "-c", commands], capture_output=True,
                         text=True, check=True, timeout=600)
    lines = run.stdout.splitlines()
    assert lines and lines[0].startswith("ABC command line:"), run
    return [line for line in lines[1:] if line.strip()]


def write_aig(path, inputs, gates, outputs):
    """Use binary AIGER literals. Gate variables follow the input variables."""
    def delta(value):
        data = bytearray()
        while value >= 128:
            data.append(128 | (value & 127))
            value >>= 7
        data.append(value)
        return data

    data = bytearray(f"aig {inputs + len(gates)} {inputs} 0 {len(outputs)} {len(gates)}\n", "ascii")
    for output in outputs:
        data.extend(f"{output}\n".encode())
    for var, pair in enumerate(gates, inputs + 1):
        high, low = sorted(pair, reverse=True)
        data.extend(delta(2 * var - high))
        data.extend(delta(high - low))
    path.write_bytes(data)


def solve_directly(inputs, gates, outputs):
    """Enumerate arbitrary subsets and apply K1-K4 directly on small DAGs."""
    nodes = tuple(range(inputs + 1, inputs + len(gates) + 1))
    drivers = {literal // 2 for literal in outputs}
    fanouts = {node: set() for node in nodes}
    paths = {pi: ((pi,),) for pi in range(1, inputs + 1)}
    for root, pair in zip(nodes, gates):
        paths[root] = []
        for literal in pair:
            child = literal // 2
            if child in fanouts:
                fanouts[child].add(root)
            paths[root].extend((root,) + tail for tail in paths[child])

    cuts = []
    for m in range(1, min(4, len(nodes)) + 1):
        for roots in combinations(nodes, m):
            routes = {route for root in roots for route in paths[root]}
            candidates = set().union(*routes) - set(roots)
            for n in range(1, min(6, len(candidates)) + 1):
                for leaves in combinations(sorted(candidates), n):
                    hits = [set(leaves).intersection(route) for route in routes]
                    if any(not hit for hit in hits):
                        continue
                    if set(leaves) != {next(iter(hit)) for hit in hits if len(hit) == 1}:
                        continue
                    body = set()
                    for route in routes:
                        for node in route:
                            if node in leaves:
                                break
                            body.add(node)
                    interior = body.difference(roots)
                    if interior & drivers or any(fanouts[node] - body for node in interior):
                        continue
                    cuts.append((len(body), roots, leaves))

    def simulate(assignment, forced):
        values = [False] + [bool(assignment & (1 << pi)) for pi in range(inputs)]
        for node, (a, b) in zip(nodes, gates):
            result = (values[a // 2] ^ (a & 1)) & (values[b // 2] ^ (b & 1))
            values.append(forced.get(node, result))
        return values, tuple(values[out // 2] ^ (out & 1) for out in outputs)

    def abc_id(var):
        # ABC allocates the PO objects before the AND objects when reading AIGER.
        return var if var <= inputs else var + len(outputs)

    @lru_cache(None)
    def line(roots, leaves):
        root_values = 1 << len(roots)
        masks = [(1 << root_values) - 1] * (1 << len(leaves))
        for assignment in range(1 << inputs):
            values, expected = simulate(assignment, {})
            u = 0
            for leaf in leaves:
                u = 2 * u + values[leaf]
            for c in range(root_values):
                forced = {root: (c >> j) & 1 for j, root in enumerate(reversed(roots))}
                if simulate(assignment, forced)[1] != expected:
                    masks[u] &= ~(1 << c)
        def ids(group):
            return " ".join(str(abc_id(var)) for var in group)

        return f"{ids(roots)}: {ids(leaves)}: " + " ".join(f"{mask:X}" for mask in masks)

    results = {}
    for k in range(2, 7):
        for l in range(1, 5):
            allowed = [cut for cut in cuts if len(cut[1]) <= l and len(cut[2]) <= k]
            best = max((cut[0] for cut in allowed), default=0)
            results[k, l] = sorted(line(r, u) for size, r, u in allowed if size == best)
    return results


def random_circuit(rng, inputs, gate_count):
    gates = []
    while len(gates) < gate_count:
        variables = rng.sample(range(1, inputs + len(gates) + 1), 2)
        pair = tuple(sorted(2 * var + rng.randrange(2) for var in variables))
        if pair not in gates:
            gates.append(pair)
    used = {literal // 2 for pair in gates for literal in pair}
    outputs = [2 * var + rng.randrange(2) for var in range(inputs + 1, inputs + gate_count + 1)
               if var not in used or rng.random() < 0.25]
    return inputs, gates, outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abc", type=Path, default=ROOT / "abc")
    parser.add_argument("--random-cases", type=int, default=24)
    args = parser.parse_args()
    binary = args.abc.resolve()
    rng = random.Random(20261127)
    # Fig. 1, the extra-PO variant from K4, independent cones, reconvergence
    # with dependent leaves, and an AIG containing only PI/constant outputs.
    figure = [(2, 6), (4, 6), (9, 11)]
    cases = [(3, figure, [13]), (3, figure, [13, 8]),
             (6, [(2, 4), (6, 8), (10, 12)], [14, 16, 18]),
             (6, [(2, 4), (4, 6), (8, 10), (10, 12)], [14, 16, 18, 20]),
             (3, [(2, 4), (8, 6), (8, 11), (4, 13)], [15]),
             (2, [], [0, 1, 2, 5])]
    cases += [random_circuit(rng, 3 + i % 3, 4 + i % 4) for i in range(args.random_cases)]
    checked = lines = 0
    with tempfile.TemporaryDirectory() as directory:
        blif = Path(directory) / "figure.blif"
        blif.write_text(".model figure\n.inputs a b c\n.outputs z\n"
                        ".names a c left\n11 1\n.names b c right\n11 1\n"
                        ".names left right z\n00 0\n.end\n")
        example = abc(binary, f'read "{blif}"; strash; lsv_kl_flex 3 2')
        assert sorted(example) == sorted([
            "7: 1 2 3: 2 2 2 1 2 1 2 1",
            "5 7: 1 2 3: A A A 5 A 5 A 5",
            "6 7: 1 2 3: A A A 5 A 5 A 5",
        ]), example
        source = Path(directory) / "case.aig"
        # Keep the same three-input function inside a network with 70 PIs.
        write_aig(source, 70, [(2, 140), (4, 140), (143, 145)], [147])
        wide = abc(binary, f'read "{source}"; lsv_kl_flex 3 2')
        assert sorted(wide) == sorted([
            "74: 1 2 70: 2 2 2 1 2 1 2 1",
            "72 74: 1 2 70: A A A 5 A 5 A 5",
            "73 74: 1 2 70: A A A 5 A 5 A 5",
        ]), wide
        for i, (inputs, gates, outputs) in enumerate(cases):
            write_aig(source, inputs, gates, outputs)
            expected = solve_directly(inputs, gates, outputs)
            # Reading binary AIGER already gives ABC a strashed AIG. Preserve its IDs.
            for (k, l), wanted in expected.items():
                actual = sorted(abc(binary, f'read "{source}"; lsv_kl_flex {k} {l}'))
                assert actual == wanted, (i, inputs, gates, outputs, k, l, actual, wanted)
                checked += 1
                lines += len(wanted)
    print(f"PASS: {len(cases)} AIGs, {checked} circuit/bound combinations, {lines} maximum-cut lines")


if __name__ == "__main__":
    main()
