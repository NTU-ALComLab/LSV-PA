#!/usr/bin/env python3
"""Bounded PA2 performance matrix with optional original-version comparison.

The repository provides circuits, not PA2 expected answers. A completed run is
labelled separately from an exact match to a completed reference run.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import socket
import subprocess
import time

CIRCUITS = ('adder', 'int2float', 'mem_ctrl', 'router', 'div', 'sqrt', 'log2', 'square')
ROW = re.compile(r'\d+(?: \d+)*:(?: \d+)*:(?: [0-9A-F]+)+')


def parse_output(path, k, l):
    rows = {}
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith('ABC command line:'): continue
        if not ROW.fullmatch(line): raise ValueError(f'unexpected stdout: {line[:160]}')
        a, b, c = line.split(':')
        roots, leaves = tuple(map(int, a.split())), tuple(map(int, b.split()))
        masks = tuple(int(x, 16) for x in c.split())
        assert 1 <= len(roots) <= l and len(leaves) <= k
        assert roots == tuple(sorted(set(roots))) and leaves == tuple(sorted(set(leaves)))
        assert not set(roots) & set(leaves) and len(masks) == 1 << len(leaves)
        assert all(0 <= mask < (1 << (1 << len(roots))) for mask in masks)
        assert c == ''.join(f' {mask:X}' for mask in masks)
        assert (roots, leaves) not in rows
        rows[(roots, leaves)] = masks
    assert rows, 'no cut output on a nontrivial benchmark'
    return rows


def execute(binary, command, timeout, out, k, l):
    stderr = out.with_suffix('.stderr')
    metrics = out.with_suffix('.time')
    argv = [str(binary), '-c', command]
    if platform.system() == 'Linux':
        argv = ['/usr/bin/time', '-v', '-o', str(metrics)] + argv
    started = time.monotonic()
    record = {'command': argv, 'timeout_seconds': timeout, 'stdout': str(out),
              'stderr': str(stderr), 'started_utc': datetime.now(timezone.utc).isoformat()}
    with out.open('w') as stdout, stderr.open('w') as err:
        proc = subprocess.Popen(argv, stdout=stdout, stderr=err, start_new_session=True)
        try:
            rc = proc.wait(timeout=timeout)
            record.update(exit_code=rc, status='completed' if rc == 0 else 'failed')
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            record.update(exit_code=None, status='timeout')
    record['wall_seconds'] = time.monotonic() - started
    rows = None
    if record['status'] == 'completed':
        try:
            rows = parse_output(out, k, l)
            record['maximum_cut_count'] = len(rows)
            record['canonical_sha256'] = hashlib.sha256(
                repr(sorted(rows.items())).encode()).hexdigest()
        except (ValueError, AssertionError) as exc:
            record.update(status='invalid_output', error=str(exc))
    if metrics.exists():
        match = re.search(r'Maximum resident set size \(kbytes\): (\d+)', metrics.read_text())
        if match: record['max_rss_kib'] = int(match[1])
    return record, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--abc', required=True, type=Path)
    parser.add_argument('--reference', type=Path)
    parser.add_argument('--benchmarks', default=Path('lsv/pa1/benchmarks'), type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--timeout', type=float, default=600)
    parser.add_argument('--reference-timeout', type=float, default=5)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--suite', choices=('all', 'screen'), default='all')
    parser.add_argument('--validate-only', action='store_true')
    parser.add_argument('--cases', nargs='+', help='Focused cases as circuit:k:l')
    args = parser.parse_args()
    assert args.jobs > 0 and args.timeout > 0 and args.reference_timeout > 0
    args.abc = args.abc.resolve()
    assert args.abc.is_file() and os.access(args.abc, os.X_OK), args.abc
    if args.reference:
        args.reference = args.reference.resolve()
        assert args.reference.is_file() and os.access(args.reference, os.X_OK)
    args.benchmarks = args.benchmarks.resolve()
    assert all((args.benchmarks / f'{name}.blif').is_file() for name in CIRCUITS)
    cases = [(name, k, l) for name in CIRCUITS for k in range(2, 7) for l in range(1, 5)]
    if args.suite == 'screen':
        cases = [(name, 4, 4) for name in CIRCUITS] + [(name, 6, 4) for name in CIRCUITS[4:]]
    if args.cases:
        cases = []
        for item in args.cases:
            name, k, l = item.split(':')
            k, l = int(k), int(l)
            assert name in CIRCUITS and 2 <= k <= 6 and 1 <= l <= 4
            assert (name, k, l) not in cases
            cases.append((name, k, l))
    if args.validate_only:
        print(f'Validated {len(cases)} cases, {args.jobs} workers, limit {args.timeout:g}s')
        return 0
    args.output.mkdir(parents=True, exist_ok=False)
    manifest = {'started_utc': datetime.now(timezone.utc).isoformat(), 'host': socket.gethostname(),
                'platform': platform.platform(), 'jobs': args.jobs, 'cases': cases,
                'timeout': args.timeout, 'reference_timeout': args.reference_timeout,
                'hashes': {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in [args.abc] + ([args.reference] if args.reference else [])},
                'source_hashes': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in Path(__file__).resolve().parent.iterdir()
                                  if p.name in ('lsvCmd.cpp', 'lsvKlFlex.h', 'test_kl_flex.py', 'benchmark_kl_flex.py')},
                'circuits': {name: hashlib.sha256((args.benchmarks / f'{name}.blif').read_bytes()).hexdigest()
                             for name in CIRCUITS}}
    (args.output / 'manifest.json').write_text(json.dumps(manifest, indent=2))

    def run_case(case):
        name, k, l = case
        directory = args.output / f'{name}-k{k}-l{l}'
        directory.mkdir()
        command = f'read_blif {args.benchmarks / (name + ".blif")}; strash; lsv_kl_flex {k} {l}'
        record, rows = execute(args.abc, command, args.timeout, directory / 'candidate.stdout', k, l)
        result = {'circuit': name, 'k': k, 'l': l, 'candidate': record,
                  'comparison': 'not_run'}
        if args.reference and record['status'] == 'completed':
            reference, expected = execute(args.reference, command, args.reference_timeout,
                                          directory / 'reference.stdout', k, l)
            result['reference'] = reference
            if expected is not None:
                result['comparison'] = 'match' if expected == rows else 'MISMATCH'
            else: result['comparison'] = 'reference_' + reference['status']
        (directory / 'result.json').write_text(json.dumps(result, indent=2))
        return result

    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run_case, case) for case in cases]
        with (args.output / 'results.jsonl').open('w') as log:
            for future in as_completed(futures):
                result = future.result()
                results.append(result)
                log.write(json.dumps(result) + '\n'); log.flush()
                print(f'{result["circuit"]} k={result["k"]} l={result["l"]}: '
                      f'{result["candidate"]["status"]} {result["candidate"]["wall_seconds"]:.3f}s '
                      f'{result["comparison"]}', flush=True)
    summary = {'total': len(results),
               'completed': sum(x['candidate']['status'] == 'completed' for x in results),
               'timeouts': sum(x['candidate']['status'] == 'timeout' for x in results),
               'reference_matches': sum(x['comparison'] == 'match' for x in results),
               'mismatches': sum(x['comparison'] == 'MISMATCH' for x in results),
               'failed': [f'{x["circuit"]}-k{x["k"]}-l{x["l"]}' for x in results
                          if x['candidate']['status'] != 'completed' or x['comparison'] == 'MISMATCH']}
    (args.output / 'summary.json').write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary), flush=True)
    return int(bool(summary['failed']))


if __name__ == '__main__':
    raise SystemExit(main())
