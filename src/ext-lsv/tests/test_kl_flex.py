"""Run with python3 src/ext-lsv/tests/test_kl_flex.py [path/to/abc]."""
import itertools
import random
import re
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path


ABC = Path(sys.argv[1] if len(sys.argv) > 1 else "abc").resolve()


def run(directory, commands):
    result = subprocess.run([str(ABC), "-s", "-c", commands], cwd=directory,
                            capture_output=True, text=True, check=True, timeout=30)
    return result.stdout.split("\n", 1)[1].strip().splitlines()


def subsets(items, limit):
    return itertools.chain.from_iterable(itertools.combinations(sorted(items), n)
                                         for n in range(1, min(len(items), limit) + 1))


def oracle(dot, k, l):
    # Read ABC's drawing so that structural hashing and ABC node IDs are reflected.
    pins = {}
    for dst, src, style in re.findall(r'Node(\d+) -> Node(\d+) \[style = (solid|dotted)', dot):
        pins.setdefault(int(dst), []).append((int(src), style == "dotted"))
    outputs = {int(i) for i in re.findall(r'Node(\d+) \[label = .*?shape = invtriangle', dot)}
    inputs = sorted(int(i) for i in re.findall(r'Node(\d+) \[label = .*?shape = triangle', dot))
    constants = {int(i) for i in re.findall(r'Node(\d+) \[label = "Const1"', dot)}
    gates = set(pins) - outputs
    consumers = {g: {v for v, edges in pins.items() if any(i == g for i, _ in edges)}
                 for g in gates}

    @lru_cache(None)
    def paths(node):
        if node in inputs:
            return [(node,)]
        if node in constants:
            return []
        return [(node,) + tail for src, _ in pins[node] for tail in paths(src)]

    best, winners = 0, []
    for roots in subsets(gates, l):
        paths_to_pi = [p for root in roots for p in paths(root)]
        for leaves in subsets(set().union(*paths_to_pi) - set(roots), k):
            stops = [set(p).intersection(leaves) for p in paths_to_pi]
            if not all(stops) or any({u} not in stops for u in leaves):
                continue
            inside = set()
            for p in paths_to_pi:
                inside.update(p[:next(i for i, x in enumerate(p) if x in leaves)])
            if any(consumers[x] - inside for x in inside - set(roots)):
                continue
            if len(inside) > best:
                best, winners = len(inside), []
            if len(inside) == best:
                winners.append((roots, leaves))

    def evaluate(node, values):
        if node in constants:
            return 1
        if node not in values:
            values[node] = int(all(evaluate(src, values) ^ inv for src, inv in pins[node]))
        return values[node]

    lines = []
    for roots, leaves in winners:
        root_words = list(itertools.product(range(2), repeat=len(roots)))
        masks = [(1 << len(root_words)) - 1] * (1 << len(leaves))
        for bits in itertools.product(range(2), repeat=len(inputs)):
            original = dict(zip(inputs, bits))
            z = [evaluate(o, original) for o in outputs]
            u = sum(evaluate(v, original) << j for j, v in enumerate(reversed(leaves)))
            for c, word in enumerate(root_words):
                forced = dict(zip(inputs, bits))
                forced.update(zip(roots, word))
                if [evaluate(o, forced) for o in outputs] != z:
                    masks[u] &= ~(1 << c)
        lines.append(" ".join(map(str, roots)) + ": " + " ".join(map(str, leaves)) +
                     ": " + " ".join(format(m, "X") for m in masks))
    return sorted(lines)


def random_blif(seed):
    rng = random.Random(seed)
    signals = ["a", "b", "c", "d"]
    gates = []
    for i in range(6):
        a, b = rng.sample(signals, 2)
        gates.append(f".names {a} {b} g{i}\n{rng.randrange(2)}{rng.randrange(2)} 1")
        signals.append(f"g{i}")
    return ("\n".join([".model test", ".inputs a b c d", ".outputs z y", *gates,
                       ".names g5 z", "0 1", f".names g{rng.randrange(5)} y", "1 1",
                       ".end"]) + "\n")


def main():
    pairs = list(itertools.product(range(2, 7), range(1, 5)))
    fig = (".model fig\n.inputs a b c\n.outputs z\n.names a c ac\n11 1\n"
           ".names b c bc\n11 1\n.names ac bc z\n00 0\n.end\n")
    # Exercise a PO on an interior node, disconnected roots, joint masking,
    # and six independent leaves (including assignments beyond bit 31).
    extra_po = fig.replace(".outputs z", ".outputs z ac")
    wide = (".model wide\n.inputs a b c d e f\n.outputs z y\n.names a b ab\n11 1\n"
            ".names c d cd\n11 1\n.names e f y\n11 1\n.names ab cd z\n11 1\n.end\n")
    constant_po = fig.replace(".outputs z", ".outputs z one zero").replace(
        ".end", ".names one\n1\n.names zero\n.end")
    circuits = [fig, extra_po, wide, constant_po] + [random_blif(i) for i in range(32)]
    with tempfile.TemporaryDirectory() as directory:
        circuit = Path(directory, "test.blif")
        for case, blif in enumerate(circuits):
            circuit.write_text(blif)
            commands = ["read test.blif", "strash", "write_dot test.dot"]
            for k, l in pairs:
                commands.extend(["echo CASE", f"lsv_kl_flex {k} {l}"])
            lines = run(directory, "; ".join(commands))
            dot = Path(directory, "test.dot").read_text()
            for k, l in pairs:
                assert lines.pop(0).strip() == "CASE"
                end = next((i for i, line in enumerate(lines) if line.strip() == "CASE"), len(lines))
                actual, lines = sorted(lines[:end]), lines[end:]
                expected = oracle(dot, k, l)
                assert actual == expected, (case, k, l, expected, actual)
                if case == 0 and (k, l) == (3, 2):
                    assert actual == ["5 7: 1 2 3: A A A 5 A 5 A 5",
                                      "6 7: 1 2 3: A A A 5 A 5 A 5",
                                      "7: 1 2 3: 2 2 2 1 2 1 2 1"]
        circuit.write_text(".model wire\n.inputs a\n.outputs z\n.names a z\n1 1\n.end\n")
        assert run(directory, "read test.blif; strash; lsv_kl_flex 6 4") == []
    print(f"Passed {len(circuits) * len(pairs)} exhaustive comparisons and the empty-cut case.")


if __name__ == "__main__":
    main()
