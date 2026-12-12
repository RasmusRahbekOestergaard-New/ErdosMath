#!/usr/bin/env python3
"""Bounded exhaustive search for Erdos 307; Python standard library only.

For each support S of exactly k primes <= B with sum(1/p) > 2, test
H +/- 2R for squares, where R=prod(S) and H=sum(R/p). Reconstruct the only
possible split from those square roots, and check the original identity.
All mathematical pruning uses integers; the time limit is wall-clock only.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path
import time


def primes_through(limit):
    if limit < 2:
        return []
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            count = (limit - p * p) // p + 1
            sieve[p * p:limit + 1:p] = b'\x00' * count
    return [p for p in range(2, limit + 1) if sieve[p]]


def best_blocks(primes, size):
    """Product/numerator of each consecutive block of at most size primes."""
    blocks = []
    for i in range(len(primes) + 1):
        row = [(1, 0)]
        m, n = 1, 0
        for p in primes[i:i + size]:
            n, m = n * p + m, m * p
            row.append((m, n))
        blocks.append(row)
    return blocks


class TimedOut(Exception):
    pass


def enumerate_supports(primes, size, visit, deadline=None, threshold=Fraction(2)):
    """Visit exactly the supports whose reciprocal sum exceeds threshold.

    For a prefix and need unchosen primes, the next need primes in sorted
    order maximize the possible remaining reciprocal sum. If that upper
    bound is <= threshold, no continuation of this prefix can qualify.
    """
    blocks = best_blocks(primes, size)
    chosen = []
    stats = {'nodes': 0, 'pruned_prefixes': 0}
    tnum, tden = threshold.numerator, threshold.denominator

    def dfs(i, need, m, n):
        stats['nodes'] += 1
        if deadline is not None and (stats['nodes'] & 1023) == 1:
            if time.monotonic() >= deadline:
                raise TimedOut
        if need == 0:
            if n * tden > tnum * m:
                visit(tuple(chosen), m, n)
            return
        last_start = len(primes) - need
        while i <= last_start:
            bm, bn = blocks[i][need]
            if (n * bm + bn * m) * tden <= tnum * m * bm:
                stats['pruned_prefixes'] += 1
                return
            p = primes[i]
            chosen.append(p)
            dfs(i + 1, need - 1, m * p, n * p + m)
            chosen.pop()
            i += 1

    complete = True
    try:
        dfs(0, size, 1, 0)
    except TimedOut:
        complete = False
    return complete, stats


MODULI = (64, 63, 65, 11, 17, 19, 23, 31, 37, 41)
RESIDUES = tuple(frozenset(x * x % m for x in range(m)) for m in MODULI)


def reconstruct_and_verify(support, r, h):
    """Squares are necessary only; certify the original equation too."""
    plus, minus = h + 2 * r, h - 2 * r
    if minus < 0:
        return None
    s, d = isqrt(plus), isqrt(minus)
    if s * s != plus or d * d != minus:
        return None
    if (s + d) % 2:
        return None
    a, b = (s + d) // 2, (s - d) // 2
    if a <= 1 or b <= 1 or a * b != r:
        return None
    pset = tuple(p for p in support if a % p == 0)
    qset = tuple(p for p in support if b % p == 0)
    if set(pset) & set(qset) or set(pset) | set(qset) != set(support):
        return None
    if prod(pset) != a or prod(qset) != b:
        return None
    np = sum(a // p for p in pset)
    nq = sum(b // q for q in qset)
    if np * nq != a * b:
        return None
    # Independent Fraction check before reporting any positive result.
    sp = sum((Fraction(1, p) for p in pset), Fraction())
    sq = sum((Fraction(1, q) for q in qset), Fraction())
    assert sp * sq == 1
    return {'P': list(pset), 'Q': list(qset), 'sum_P': str(sp), 'sum_Q': str(sq)}


def self_check():
    """Compare branch pruning with direct enumeration on positive cases."""
    ps = primes_through(37)
    for size in (0, 2, 4, 6):
        for threshold in (Fraction(1, 2), Fraction(1), Fraction(3, 2)):
            expected = {
                s for s in combinations(ps, size)
                if sum((Fraction(1, p) for p in s), Fraction()) > threshold
            }
            found = set()
            def visit(s, m, n):
                assert m == prod(s)
                assert n == sum(m // p for p in s)
                found.add(s)
            complete, _ = enumerate_supports(ps, size, visit, threshold=threshold)
            assert complete and found == expected
    # Fabricated H gives both squares (25 and 1) but is no real solution.
    assert reconstruct_and_verify((2, 3), 6, 13) is None
    return 'passed: exact enumeration vs independent Fraction/combinations; false-positive square case rejected'


def run(size, ceiling, seconds):
    checked = self_check()
    started = time.monotonic()
    primes = primes_through(ceiling)
    result = {
        'problem': 'Erdos 307',
        'support_size': size,
        'max_prime': ceiling,
        'available_primes': len(primes),
        'possible_supports_before_pruning': comb(len(primes), size) if size <= len(primes) else 0,
        'self_check': checked,
        'supports_with_reciprocal_sum_gt_2': 0,
        'rejected_by_modular_square_test': 0,
        'rejected_by_integer_square_test': 0,
        'passed_both_square_tests': 0,
        'rejected_by_original_identity': 0,
        'largest_prime_in_visited_qualifying_support': None,
        'solutions': [],
    }

    def visit(s, r, h):
        result['supports_with_reciprocal_sum_gt_2'] += 1
        result['largest_prime_in_visited_qualifying_support'] = max(
            result['largest_prime_in_visited_qualifying_support'] or 0, s[-1])
        plus, minus = h + 2 * r, h - 2 * r
        for m, qr in zip(MODULI, RESIDUES):
            if plus % m not in qr or minus % m not in qr:
                result['rejected_by_modular_square_test'] += 1
                return
        u, v = isqrt(plus), isqrt(minus)
        if u * u != plus or v * v != minus:
            result['rejected_by_integer_square_test'] += 1
            return
        result['passed_both_square_tests'] += 1
        answer = reconstruct_and_verify(s, r, h)
        if answer is None:
            result['rejected_by_original_identity'] += 1
        else:
            result['solutions'].append(answer)

    deadline = started + seconds if seconds > 0 else None
    complete, stats = enumerate_supports(primes, size, visit, deadline)
    result.update(stats)
    result['complete_for_stated_size_and_prime_ceiling'] = complete
    result['elapsed_seconds'] = round(time.monotonic() - started, 6)
    result['scope_note'] = (
        'A complete result excludes only supports of the stated size with every prime <= max_prime. '
        'Larger primes and other sizes remain outside scope. This is exact Python computation, not a Lean proof. '
        'A timed-out result is partial and does not exclude its full stated scope.'
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--size', type=int, default=59)
    parser.add_argument('--max-prime', type=int, default=793)
    parser.add_argument('--seconds', type=float, default=30, help='0 disables the wall-clock limit')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.size < 1 or args.max_prime < 2 or args.seconds < 0:
        parser.error('size >= 1, max-prime >= 2, seconds >= 0 required')
    result = run(args.size, args.max_prime, args.seconds)
    report = json.dumps(result, indent=2)
    if args.output:
        args.output.write_text(report + '\n')
    print(report, flush=True)


if __name__ == '__main__':
    main()
