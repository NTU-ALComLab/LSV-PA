#!/usr/bin/env python3
"""Compare lsv_kl_flex with an independent exhaustive small-network oracle.

Run from the repository root:
    python3 src/ext-lsv/tests/test_kl_flex.py --abc ./abc
Only temporary files are written. No Python packages are required.
"""

import argparse
import itertools
from pathlib import Path
import random
import re
import subprocess
import tempfile


SAMPLE = """.model sample
.inputs a b c
.outputs z
.names a c n5
11 1
.names b c n6
11 1
.names n5 n6 z
00 1
.end
"""


class Aig:
    """Read actual ABC object IDs and complemented edges from its DOT export."""

    def __init__(self, dot):
        self.pi, self.ands, self.po, self.constants = [], [], [], {}
        self.edges, self.fanouts = {}, {}
        for match in re.finditer(
            r'Node(\d+) \[label = "([^"]*)", shape = (\w+)', dot
        ):
            node, label, shape = int(match[1]), match[2], match[3]
            if shape == "triangle":
                self.pi.append(node)
            elif shape == "invtriangle":
                self.po.append(node)
            elif label.startswith("Const"):
                self.constants[node] = int(label[-1])
            else:
                self.ands.append(node)
        for match in re.finditer(
            r'Node(\d+) -> Node(\d+) \[style = (solid|dotted)\]', dot
        ):
            target, source, inverted = int(match[1]), int(match[2]), match[3] == "dotted"
            self.edges.setdefault(target, []).append((source, inverted))
            self.fanouts.setdefault(source, []).append(target)
        self.pi.sort()
        self.ands.sort()
        self.po.sort()
        assert all(len(self.edges[node]) == 2 for node in self.ands)

    def inside(self, roots, leaves):
        """Return all ANDs reached before leaves, or None for an uncut PI path."""
        pending, reached = list(roots), set()
        while pending:
            node = pending.pop()
            if node in leaves or node in self.constants or node in reached:
                continue
            if node in self.pi:
                return None
            reached.add(node)
            pending.extend(source for source, _ in self.edges[node])
        return reached

    def maximum_cuts(self, k, l):
        """Enumerate arbitrary U,V subsets, independently of cut-merge DP."""
        best, cuts = -1, []
        universe = self.pi + self.ands
        for m in range(1, min(l, len(self.ands)) + 1):
            for roots_tuple in itertools.combinations(self.ands, m):
                roots = set(roots_tuple)
                possible = sorted(set(universe) - roots)
                for n in range(min(k, len(possible)) + 1):
                    for leaves_tuple in itertools.combinations(possible, n):
                        leaves = set(leaves_tuple)
                        inside = self.inside(roots, leaves)
                        if inside is None or len(inside) < best:
                            continue
                        if any(self.inside(roots, leaves - {u}) is not None for u in leaves):
                            continue
                        if any(
                            target not in inside
                            for node in inside - roots
                            for target in self.fanouts.get(node, [])
                        ):
                            continue
                        if len(inside) > best:
                            best, cuts = len(inside), []
                        cuts.append((roots_tuple, leaves_tuple))
        return cuts

    def evaluate(self, inputs, forced=None):
        values = dict(zip(self.pi, inputs))
        values.update(self.constants)
        forced = forced or {}

        def get(node):
            if node in forced:
                return forced[node]
            if node not in values:
                fanins = [get(source) ^ inv for source, inv in self.edges[node]]
                values[node] = all(fanins)
            return values[node]

        for node in self.ands + self.po:
            get(node)
        return values, tuple(get(po) for po in self.po)

    def flexibility(self, roots, leaves):
        full = (1 << (1 << len(roots))) - 1
        masks = [full] * (1 << len(leaves))
        for inputs in itertools.product((0, 1), repeat=len(self.pi)):
            values, original = self.evaluate(inputs)
            u = 0
            for leaf in leaves:
                u = (u << 1) | int(values[leaf])
            for c, bits in enumerate(itertools.product((0, 1), repeat=len(roots))):
                _, changed = self.evaluate(inputs, dict(zip(roots, bits)))
                if changed != original:
                    masks[u] &= ~(1 << c)
        return tuple(masks)


def run_case(abc, directory, name, blif, k, l, transform=""):
    source = directory / (name + ".blif")
    before = directory / (name + "_before.dot")
    after = directory / (name + "_after.dot")
    source.write_text(blif)
    command = (
        f"read {source}; strash; {transform} write_dot {before}; "
        f"lsv_kl_flex {k} {l}; write_dot {after}"
    )
    result = subprocess.run([abc, "-q", command], text=True, capture_output=True, timeout=60)
    assert result.returncode == 0, result.stderr + result.stdout
    assert "Error:" not in result.stdout, result.stdout
    # DOT includes a wall-clock timestamp; compare the graph independently
    # of whether the command crossed a one-second boundary.
    normalized = lambda text: re.sub(r"Time was [^\n]*", "", text)
    assert normalized(before.read_text()) == normalized(after.read_text()), (
        name, "Command changed the original network")
    aig = Aig(before.read_text())
    actual = {}
    for line in result.stdout.splitlines():
        parts = line.split(":")
        assert len(parts) == 3, (name, line)
        roots = tuple(map(int, parts[0].split()))
        leaves = tuple(map(int, parts[1].split()))
        assert roots == tuple(sorted(roots)) and leaves == tuple(sorted(leaves))
        key = (roots, leaves)
        assert key not in actual, (name, "duplicate", key)
        assert all(re.fullmatch(r"0|[1-9A-F][0-9A-F]*", text) for text in parts[2].split())
        actual[key] = tuple(int(text, 16) for text in parts[2].split())
    expected = {
        (roots, leaves): aig.flexibility(roots, leaves)
        for roots, leaves in aig.maximum_cuts(k, l)
    }
    assert actual == expected, (name, k, l, actual, expected)
    return actual


def random_blif(rng, index):
    inputs = ["a", "b", "c", "d"][:rng.randint(2, 4)]
    signals = inputs[:]
    lines = []
    for gate in range(rng.randint(3, 7)):
        a, b = rng.sample(signals, 2)
        name = f"n{gate}"
        cube = "".join(str(rng.randrange(2)) for _ in range(2))
        lines.extend([f".names {a} {b} {name}", f"{cube} 1"])
        signals.append(name)
    outputs = [signals[-1]] + rng.sample(signals[:-1], rng.randint(0, 2))
    for i, signal in enumerate(outputs):
        lines.extend([f".names {signal} z{i}", f"{rng.randrange(2)} 1"])
    return "\n".join([
        f".model random{index}", ".inputs " + " ".join(inputs),
        ".outputs " + " ".join(f"z{i}" for i in range(len(outputs))),
        *lines, ".end", "",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abc", default="./abc")
    parser.add_argument("--random-cases", type=int, default=30)
    args = parser.parse_args()
    abc = str(Path(args.abc).resolve())
    rng = random.Random(2026)
    tested = 0
    with tempfile.TemporaryDirectory(prefix="lsv-pa2-") as temp:
        directory = Path(temp)
        # The sample includes nested roots, interacting root values and K3's
        # subtle redundant leaf. Check its published output explicitly too.
        sample = run_case(abc, directory, "sample", SAMPLE, 3, 2)
        assert sample == {
            ((7,), (1, 2, 3)): (2, 2, 2, 1, 2, 1, 2, 1),
            ((5, 7), (1, 2, 3)): (10, 10, 10, 5, 10, 5, 10, 5),
            ((6, 7), (1, 2, 3)): (10, 10, 10, 5, 10, 5, 10, 5),
        }
        tested += 1
        for k in range(2, 7):
            for l in range(1, 5):
                run_case(abc, directory, f"sample_{k}_{l}", SAMPLE, k, l)
                tested += 1
        # Extra PO exposes what would otherwise be an interior node (K4).
        run_case(abc, directory, "extra_po", SAMPLE.replace(
            ".outputs z", ".outputs z t").replace(
                ".end", ".names n5 t\n1 1\n.end"), 3, 2)
        tested += 1
        # Four roots exercise all 16 bits of the hexadecimal masks.
        four_roots = """.model four
.inputs a b c d
.outputs w x y z
.names a b w
11 1
.names a c x
11 1
.names b d y
11 1
.names c d z
11 1
.end
"""
        run_case(abc, directory, "four", four_roots, 4, 4)
        tested += 1
        six_leaves = """.model six
.inputs a b c d e f
.outputs w x y
.names a b w
11 1
.names c d x
01 1
.names e f y
10 1
.end
"""
        run_case(abc, directory, "six", six_leaves, 6, 4)
        tested += 1
        # a&b and !a&c cannot both be 1. With k=2 their joint cut has
        # an unreachable leaf value whose allowed-root mask must be 3.
        unreachable = """.model unreachable
.inputs a b c
.outputs z
.names a b x
11 1
.names a c y
01 1
.names x y z
00 1
.end
"""
        masks = run_case(abc, directory, "unreachable", unreachable, 2, 1)
        assert any(3 in values for values in masks.values())
        tested += 1
        # The definition also permits a leaf downstream of another root.
        # Constrain U in the original copy when evaluating such a cut.
        dependent_leaf = """.model dependent
.inputs a b c d
.outputs v1 v2
.names a b v1
11 1
.names v1 c u
11 1
.names u d v2
11 1
.end
"""
        run_case(abc, directory, "dependent", dependent_leaf, 3, 2)
        tested += 1
        # Constants and PI-only circuits have no KL roots and print nothing.
        for name, blif in [
            ("empty", ".model empty\n.inputs a\n.outputs z\n.names a z\n1 1\n.end\n"),
            ("constant", ".model constant\n.inputs a\n.outputs z\n.names z\n1\n.end\n"),
        ]:
            run_case(abc, directory, name, blif, 6, 4)
            tested += 1
        for i in range(args.random_cases):
            run_case(abc, directory, f"random_{i}", random_blif(rng, i),
                     rng.randint(2, 6), rng.randint(1, 4),
                     "balance; rewrite;" if i % 3 == 0 else "")
            tested += 1
        # Argument errors and sequential networks must be rejected explicitly.
        for command in ["lsv_kl_flex", "lsv_kl_flex 1 2", "lsv_kl_flex 6 5",
                        "lsv_kl_flex 3x 2", "lsv_kl_flex 3 2 extra"]:
            result = subprocess.run([abc, "-q", command], text=True, capture_output=True)
            assert "usage: lsv_kl_flex" in result.stdout + result.stderr
        latch = directory / "latch.blif"
        latch.write_text(".model latch\n.inputs a\n.outputs z\n.latch a z 0\n.end\n")
        for command in ["lsv_kl_flex 3 2", f"read {latch}; strash; lsv_kl_flex 3 2"]:
            result = subprocess.run([abc, "-q", command], text=True, capture_output=True)
            assert "Error:" in result.stdout + result.stderr
    print(f"Passed {tested} cases against exhaustive cut and flexibility enumeration.")


if __name__ == "__main__":
    main()
