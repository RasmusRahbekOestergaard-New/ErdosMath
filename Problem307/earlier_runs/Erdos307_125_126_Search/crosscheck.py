#!/usr/bin/env python3
"""Compare omission enumeration with the previous independent traversal."""
from fractions import Fraction
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'
DATA.mkdir(exist_ok=True)


def primes_through(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def positive_check(r):
    for key in ['solutions', 'other_cardinality_solutions']:
        for answer in r.get(key, []):
            P, Q = answer['P'], answer['Q']
            assert len(P) == len(set(P)) and len(Q) == len(set(Q))
            assert not set(P) & set(Q)
            assert len(P) + len(Q) == r['support_size']
            pool = set(primes_through(r['max_prime']))
            assert set(P) | set(Q) <= pool
            sp = sum((Fraction(1, p) for p in P), Fraction())
            sq = sum((Fraction(1, q) for q in Q), Fraction())
            assert sp * sq == 1
            if key == 'solutions':
                assert len(P) == r['left_size'] and len(Q) == r['right_size']


def run_new(left, right, cap, prefix=(), require=False, save=None):
    command = [str(ROOT / 'omission_search'), '--left-size', str(left),
               '--right-size', str(right), '--max-prime', str(cap), '--seconds', '60']
    if prefix:
        command += ['--omit-prefix', ','.join(map(str, prefix))]
    if require:
        command += ['--require-largest', '1']
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=True)
    r = json.loads(result.stdout)
    assert r['complete_for_stated_scope']
    assert r['supports_rejected_by_exact_mass_bound'] + r['supports_with_reciprocal_sum_gt_2'] == r['possible_supports_before_pruning']
    assert r['supports_with_reciprocal_sum_gt_2'] == r['rejected_by_modular_square_test'] + r['rejected_by_integer_square_test'] + r['passed_both_square_tests']
    positive_check(r)
    if save:
        (DATA / save).write_text(json.dumps(r, indent=2) + '\n')
    return r


def run_reference(size, cap, require=False):
    command = [str(ROOT / 'reference_search'), '--size', str(size),
               '--max-prime', str(cap), '--seconds', '60']
    if require:
        command += ['--fixed-largest', str(cap)]
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=True)
    r = json.loads(result.stdout)
    assert r['complete_for_stated_size_and_prime_ceiling']
    return r


def main():
    checks = []
    cases = [(29, 30, 293), (30, 30, 313), (30, 31, 313),
             (31, 31, 313), (125, 126, 1607), (125, 126, 1609)]
    for left, right, cap in cases:
        name = f'complete_{left}_{right}_max{cap}.json'
        new = run_new(left, right, cap, save=name)
        old = run_reference(left + right, cap)
        for key in ['possible_supports_before_pruning', 'supports_with_reciprocal_sum_gt_2', 'passed_both_square_tests']:
            assert new[key] == old[key], (left, right, cap, key)
        assert not new['solutions'] and not new['other_cardinality_solutions'] and not old['solutions']
        row = {'left_size': left, 'right_size': right, 'max_prime': cap,
               'qualifying_supports': new['supports_with_reciprocal_sum_gt_2'],
               'omission_seconds': new['elapsed_seconds'], 'reference_seconds': old['elapsed_seconds'],
               'matched': True}
        checks.append(row)
        print(json.dumps(row), flush=True)

    new = run_new(125, 126, 1609, require=True, save='required_max1609.json')
    old = run_reference(251, 1609, require=True)
    assert new['supports_with_reciprocal_sum_gt_2'] == old['supports_with_reciprocal_sum_gt_2']
    a = json.loads((DATA / 'complete_125_126_max1609.json').read_text())
    b = json.loads((DATA / 'complete_125_126_max1607.json').read_text())
    assert a['supports_with_reciprocal_sum_gt_2'] - b['supports_with_reciprocal_sum_gt_2'] == new['supports_with_reciprocal_sum_gt_2']
    checks.append({'test': 'required largest prime equals difference of full searches', 'matched': True})

    # Check that all exact first-omission pieces form a disjoint full traversal.
    pool = primes_through(283)
    full = run_new(29, 30, 283)
    parts = [run_new(29, 30, 283, (p,)) for p in pool[:len(pool) - 2 + 1]]
    assert sum(r['possible_supports_before_pruning'] for r in parts) == comb(len(pool), 2)
    assert sum(r['supports_with_reciprocal_sum_gt_2'] for r in parts) == full['supports_with_reciprocal_sum_gt_2']
    checks.append({'test': 'first-omission pieces partition a complete nontrivial scope', 'matched': True})

    # Independent algebra check, using a different direct product/sum computation.
    pool = primes_through(37)
    K = prod(pool)
    H = sum(K // p for p in pool)
    for omitted in combinations(pool, 3):
        selected = [p for p in pool if p not in omitted]
        d = prod(omitted)
        R = prod(selected)
        N = sum(R // p for p in selected)
        h = H - sum(K // p for p in omitted)
        assert K == d * R and h == d * N
        assert d * (h + 2 * K) == d * d * (N + 2 * R)
        assert d * (h - 2 * K) == d * d * (N - 2 * R)
    checks.append({'test': 'scaled square identities vs direct subset products', 'matched': True})
    (ROOT / 'crosscheck_results.json').write_text(json.dumps(checks, indent=2) + '\n')
    print('All omission-method crosschecks passed.', flush=True)


if __name__ == '__main__':
    main()
