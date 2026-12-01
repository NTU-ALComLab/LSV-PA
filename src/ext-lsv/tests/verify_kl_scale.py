#!/usr/bin/env python3
"""Generate and exactly check a large six-PI/four-PO PA2 instance."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_kl_flex import ROOT, abc, write_aig


def generate(directory, length):
    gates, outputs = [], []
    for branch in range(4):
        prev = 2 * (branch + 1)
        for depth in range(length):
            side = 2 * (1 + (branch + depth + 1) % 6)
            gates.append((prev ^ 1, side))
            prev = 2 * (6 + len(gates))
        outputs.append(prev)

    source = directory / f"four-chains-{length}.aig"
    write_aig(source, 6, gates, outputs)
    # The entire network is feasible. Every AND must therefore be inside
    # any maximum, all four PO drivers must be roots, and all six PIs leaves.
    # Forcing any other root vector changes a PO immediately.
    masks = []
    for row in range(64):
        values = [0] + [(row >> j) & 1 for j in reversed(range(6))]
        for a, b in gates:
            values.append((values[a // 2] ^ (a & 1)) & (values[b // 2] ^ (b & 1)))
        root_value = 0
        for out in outputs:
            root_value = 2 * root_value + values[out // 2]
        masks.append(f"{1 << root_value:X}")
    roots = " ".join(str(out // 2 + len(outputs)) for out in outputs)
    expected = f"{roots}: 1 2 3 4 5 6: " + " ".join(masks)
    source.with_suffix(".expected").write_text(expected + "\n")
    return source, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abc", type=Path, default=ROOT / "abc")
    parser.add_argument("--length", type=int, default=1024, help="AND gates per branch (at least six)")
    parser.add_argument("--keep", type=Path, help="retain the generated AIG and expected output")
    args = parser.parse_args()
    if args.length < 6:
        parser.error("--length must be at least six")
    with TemporaryDirectory() as tmp:
        directory = args.keep.resolve() if args.keep else Path(tmp)
        directory.mkdir(exist_ok=True, parents=True)
        source, expected = generate(directory, args.length)
        actual = abc(args.abc.resolve(), f'read "{source}"; strash; lsv_kl_flex 6 4')
        assert actual == [expected], (source, actual, expected)
        print(f"PASS: {4 * args.length} ANDs, unique maximum, all 64 masks")


if __name__ == "__main__":
    main()
