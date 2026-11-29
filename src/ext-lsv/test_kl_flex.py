#!/usr/bin/env python3
"""Independent exhaustive oracle for small AIGs. Usage: python3 .../test_kl_flex.py ./abc"""
import itertools
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def encode(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return result


def write_aig(path, npi, gates, outputs):
    raw = bytearray(f'aig {npi + len(gates)} {npi} 0 {len(outputs)} {len(gates)}\n'.encode())
    raw += ''.join(f'{x}\n' for x in outputs).encode()
    for index, pair in enumerate(gates, npi + 1):
        a, b = sorted(pair, reverse=True)
        raw += encode(2 * index - a) + encode(a - b)
    path.write_bytes(raw)


def oracle(npi, gates, outputs, k, l):
    # The AIGER reader allocates POs before AND nodes. Verify this mapping below.
    def node(index):
        return index if index <= npi else index + len(outputs)
    graph = {node(i): tuple(node(x // 2) for x in pair)
             for i, pair in enumerate(gates, npi + 1)}
    pis = set(range(1, npi + 1))
    all_nodes = sorted(pis | graph.keys())
    po_drivers = {node(x // 2) for x in outputs}
    fanout = {x: set() for x in all_nodes}
    for v, pair in graph.items():
        for x in pair:
            if x: fanout[x].add(v)

    def traverse(roots, leaves):
        visited, todo = set(), list(roots)
        while todo:
            x = todo.pop()
            if x in leaves or x == 0 or x in visited: continue
            if x in pis: return None
            visited.add(x)
            todo.extend(graph[x])
        return visited

    maximum, best = [], -1
    for m in range(1, min(l, len(graph)) + 1):
        for roots in itertools.combinations(sorted(graph), m):
            available = [x for x in all_nodes if x not in roots]
            for n in range(min(k, len(available)) + 1):
                for leaves in itertools.combinations(available, n):
                    inside = traverse(roots, leaves)
                    if inside is None: continue
                    if any(traverse(roots, set(leaves) - {x}) is not None for x in leaves): continue
                    interior = inside - set(roots)
                    if any(x in po_drivers or not fanout[x] <= inside for x in interior): continue
                    if len(inside) > best: maximum, best = [], len(inside)
                    if len(inside) == best: maximum.append((roots, leaves))

    def evaluate(bits, forced):
        values = {0: 0, **dict(zip(range(1, npi + 1), bits))}
        def literal(x): return values[node(x // 2)] ^ (x & 1)
        for index, (a, b) in enumerate(gates, npi + 1):
            v = node(index)
            values[v] = forced[v] if v in forced else literal(a) & literal(b)
        return values, tuple(literal(x) for x in outputs)

    rows = {}
    assignments = list(itertools.product((0, 1), repeat=npi))
    original = [evaluate(bits, {}) for bits in assignments]
    for roots, leaves in maximum:
        masks = []
        for u in itertools.product((0, 1), repeat=len(leaves)):
            mask = 0
            for c, values in enumerate(itertools.product((0, 1), repeat=len(roots))):
                allowed = all(evaluate(bits, dict(zip(roots, values)))[1] == z
                              for bits, (v, z) in zip(assignments, original)
                              if tuple(v[x] for x in leaves) == u)
                if allowed: mask |= 1 << c
            masks.append(mask)
        rows[(roots, leaves)] = masks
    return rows, graph


def check(abc, directory, name, npi, gates, outputs, bounds):
    path = directory / f'{name}.aig'
    write_aig(path, npi, gates, outputs)
    for k, l in bounds:
        expected, graph = oracle(npi, gates, outputs, k, l)
        command = f'read_aiger {path}; lsv_print_nodes; lsv_kl_flex {k} {l}'
        proc = subprocess.run([abc, '-c', command], capture_output=True, text=True, timeout=30)
        (directory / f'{name}-{k}-{l}.log').write_text(proc.stdout + proc.stderr)
        assert proc.returncode == 0, (name, proc.returncode, proc.stderr)
        dumped, current = {}, None
        actual = {}
        for line in proc.stdout.splitlines():
            match = re.match(r'Object Id = (\d+),', line)
            if match:
                current = int(match[1]); dumped[current] = []
            match = re.match(r'  Fanin-\d+: Id = (\d+),', line)
            if match: dumped[current].append(int(match[1]))
            if re.fullmatch(r'\d+(?: \d+)*:(?: \d+)*:(?: [0-9A-F]+)+', line):
                roots, leaves, masks = line.split(':')
                key = (tuple(map(int, roots.split())), tuple(map(int, leaves.split())))
                assert key not in actual, ('duplicate', line)
                actual[key] = [int(x, 16) for x in masks.split()]
                canonical = (' '.join(map(str, key[0])) + ':' +
                             ''.join(f' {x}' for x in key[1]) + ':' +
                             ''.join(f' {x:X}' for x in actual[key]))
                assert line == canonical, ('noncanonical output', line)
        assert {x: sorted(y) for x, y in dumped.items()} == {x: sorted(y) for x, y in graph.items()}, ('reader mapping', name, dumped, graph)
        assert actual == expected, (name, k, l, actual, expected, proc.stdout)
        print(f'PASS {name} k={k} l={l}: {len(actual)} maximum cuts')


def main():
    abc = str(Path(sys.argv[1] if len(sys.argv) > 1 else './abc').resolve())
    directory = Path(tempfile.mkdtemp(prefix='lsv-kl-flex-'))
    print(f'Artifacts: {directory}', flush=True)
    cases = [
        ('fig1', 3, [(2, 6), (4, 6), (9, 11)], [13]),
        ('shared-po', 3, [(2, 6), (4, 6), (9, 11)], [13, 8]),
        ('no-and', 2, [], [2, 5, 0, 1]),
        ('nested-leaf', 4, [(2, 4), (10, 6), (12, 8)], [10, 12, 14]),
        ('unreachable', 2, [(2, 4), (2, 5), (6, 8)], [10, 7]),
        ('masked', 3, [(2, 4), (3, 4), (6, 8), (10, 12)], [14]),
    ]
    rng = random.Random(20261113)
    for i in range(24):
        npi, gates, used = 3, [], set()
        for gate in range(rng.randint(3, 6)):
            options = [pair for pair in itertools.combinations(range(2, 2 * (npi + gate + 1)), 2)
                       if pair[0] // 2 != pair[1] // 2 and pair not in used]
            pair = rng.choice(options); used.add(pair); gates.append(pair)
        # Vary PO exposure: all gates, then only sinks (allowing larger interiors).
        gate_ids = set(range(npi + 1, npi + len(gates) + 1))
        used_as_fanin = {x // 2 for pair in gates for x in pair}
        exposed = gate_ids if i < 12 else gate_ids - used_as_fanin
        outputs = [2 * x + rng.randrange(2) for x in sorted(exposed)]
        cases.append((f'random-{i}', npi, gates, outputs))
    for i in range(4):
        npi, gates, used = 4, [], set()
        for gate in range(7):
            options = [pair for pair in itertools.combinations(range(2, 2 * (npi + gate + 1)), 2)
                       if pair[0] // 2 != pair[1] // 2 and pair not in used]
            pair = rng.choice(options); used.add(pair); gates.append(pair)
        gate_ids = set(range(npi + 1, npi + len(gates) + 1))
        sinks = gate_ids - {x // 2 for pair in gates for x in pair}
        exposed = gate_ids if i < 2 else sinks
        outputs = [2 * x + rng.randrange(2) for x in sorted(exposed)]
        cases.append((f'medium-{i}', npi, gates, outputs))
    count = 0
    for case in cases:
        bounds = [(2, 1), (3, 2), (4, 2), (4, 3), (6, 4)]
        check(abc, directory, *case, bounds)
        count += len(bounds)
    figure = directory / 'fig1.aig'
    command = f'read_aiger {figure}; lsv_kl_flex 3 2; lsv_kl_flex 3 2'
    proc = subprocess.run([abc, '-c', command], capture_output=True, text=True, timeout=30)
    rows = [line for line in proc.stdout.splitlines() if re.match(r'^\d.*:', line)]
    assert proc.returncode == 0 and len(rows) == 6 and rows[:3] == rows[3:], proc.stdout
    assert set(rows[:3]) == {
        '7: 1 2 3: 2 2 2 1 2 1 2 1',
        '5 7: 1 2 3: A A A 5 A 5 A 5',
        '6 7: 1 2 3: A A A 5 A 5 A 5',
    }, rows
    for args in ['', '3', '3 2 extra', '1 1', '7 1', '3 0', '3 5', 'x 2', '3 2x',
                 '99999999999999999999999 2']:
        proc = subprocess.run([abc, '-c', f'lsv_kl_flex {args}'], capture_output=True,
                              text=True, timeout=30)
        assert 'usage: lsv_kl_flex' in proc.stdout + proc.stderr, args
    proc = subprocess.run([abc, '-c', 'lsv_kl_flex 3 2'], capture_output=True,
                          text=True, timeout=30)
    assert 'requires a combinational AIG' in proc.stdout + proc.stderr
    print('PASS exact PDF example, repeated invocation, and invalid inputs')
    print(f'PASS all {count} exhaustive comparisons')


if __name__ == '__main__':
    main()
