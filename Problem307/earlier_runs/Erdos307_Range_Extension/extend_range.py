#!/usr/bin/env python3
"""Extend the verified bounded experiment using disjoint two-largest-prime pieces.

Completed piece files are reused, making the batch resumable at piece boundaries.
Timed-out pieces restart from their beginning; they are never treated as complete.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import time

from exact_search import primes_through


ROOT = Path(__file__).resolve().parent


def validate_piece(r, size, largest, second):
    assert r['support_size'] == size
    assert r['max_prime'] == largest
    assert r['fixed_largest_primes'] == [largest, second]
    assert r['supports_with_reciprocal_sum_gt_2'] == (
        r['rejected_by_modular_square_test'] +
        r['rejected_by_integer_square_test'] + r['passed_both_square_tests'])
    assert r['passed_both_square_tests'] == (
        r['rejected_by_original_identity'] + len(r['solutions']))
    for answer in r['solutions']:
        P, Q = answer['P'], answer['Q']
        union = set(P) | set(Q)
        assert len(P) == len(set(P)) and len(Q) == len(set(Q))
        assert not set(P) & set(Q) and len(union) == size
        assert union <= set(primes_through(largest))
        assert sorted(union, reverse=True)[:2] == [largest, second]
        sp = sum((Fraction(1, p) for p in P), Fraction())
        sq = sum((Fraction(1, q) for q in Q), Fraction())
        assert sp * sq == 1


def baseline():
    """The retained complete results, checked rather than inferred from a label."""
    r59 = json.loads((ROOT / 'result_59.json').read_text())
    assert r59['support_size'] == 59 and r59['max_prime'] >= 793
    assert r59['complete_for_stated_size_and_prime_ceiling'] and not r59['solutions']
    s58 = sum((Fraction(1, p) for p in primes_through(349)[:58]), Fraction())
    assert s58 < 2 and (1 / (2 - s58)).numerator // (1 / (2 - s58)).denominator == 793
    sixty = json.loads((ROOT / 'result_gmp_60_1000.json').read_text())
    assert sixty['support_size'] == 60 and sixty['max_prime'] == 1000
    assert sixty['complete_for_stated_size_and_prime_ceiling'] and not sixty['solutions']
    for size in range(60, len(primes_through(349)) + 1):
        r = json.loads((ROOT / f'result_gmp_{size}_349.json').read_text())
        assert r['support_size'] == size and r['max_prime'] == 349
        assert r['complete_for_stated_size_and_prime_ceiling'] and not r['solutions']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', type=int, default=359)
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--seconds-per-piece', type=float, default=90)
    parser.add_argument('--budget', type=float, default=240)
    parser.add_argument('--engine', type=Path, default=ROOT / 'exact_search_shards')
    args = parser.parse_args()
    if not 349 <= args.target <= 1000:
        parser.error('This batch reuses the known 60-prime ceiling 1000; require 349 <= target <= 1000.')
    if args.workers < 1 or args.seconds_per_piece <= 0 or args.budget <= 0:
        parser.error('Workers, time per piece, and budget must be positive.')
    baseline()
    started = time.monotonic()
    deadline = started + args.budget
    all_primes = primes_through(args.target)
    jobs = []
    for largest in all_primes:
        if largest <= 349:
            continue
        pool = primes_through(largest)
        for size in range(61, len(pool) + 1):
            # With size-2 smaller primes, the second largest must have
            # at least size-2 predecessors. These are all possible choices.
            for second in pool[size - 2:-1]:
                jobs.append((size, largest, second))

    def run_piece(job):
        size, largest, second = job
        path = ROOT / f'shard_k{size}_r{largest}_q{second}.json'
        if path.exists():
            r = json.loads(path.read_text())
            validate_piece(r, *job)
            if r['complete_for_stated_size_and_prime_ceiling']:
                return job, r, 'reused'
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return job, None, 'not_started'
        cp = subprocess.run([
            str(args.engine.resolve()), '--size', str(size), '--max-prime', str(largest),
            '--fixed-largest', f'{largest},{second}',
            '--seconds', str(min(args.seconds_per_piece, remaining)),
            '--output', str(path),
        ], cwd=ROOT, capture_output=True, text=True, check=True)
        r = json.loads(cp.stdout)
        validate_piece(r, *job)
        return job, r, 'ran'

    results = {}
    states = {}
    completed = 0
    with ThreadPoolExecutor(max_workers=args.workers) as executor:
        futures = [executor.submit(run_piece, job) for job in jobs]
        for future in as_completed(futures):
            job, result, state = future.result()
            states[job] = state
            if result is not None:
                results[job] = result
                if result['complete_for_stated_size_and_prime_ceiling']:
                    completed += 1
            if len(states) % 12 == 0 or len(states) == len(jobs):
                print(json.dumps({
                    'pieces_accounted_for': len(states), 'pieces_total': len(jobs),
                    'pieces_complete': completed,
                    'qualifying_supports_in_returned_pieces': sum(
                        r['supports_with_reciprocal_sum_gt_2'] for r in results.values()),
                    'elapsed_seconds': round(time.monotonic() - started, 3),
                }), flush=True)

    complete_ceiling = 349
    for largest in all_primes:
        if largest <= 349:
            continue
        group = [job for job in jobs if job[1] == largest]
        if all(job in results and results[job]['complete_for_stated_size_and_prime_ceiling']
               and not results[job]['solutions'] for job in group):
            complete_ceiling = largest
        else:
            break
    summary = {
        'target_prime_ceiling': args.target,
        'baseline_complete_prime_ceiling': 349,
        'largest_completed_all_size_prime_ceiling': complete_ceiling,
        'workers': args.workers,
        'pieces_total': len(jobs), 'pieces_complete': completed,
        'pieces_partial': sum(not r['complete_for_stated_size_and_prime_ceiling'] for r in results.values()),
        'pieces_not_started': sum(state == 'not_started' for state in states.values()),
        'pieces_reused': sum(state == 'reused' for state in states.values()),
        'qualifying_supports_in_complete_pieces': sum(
            r['supports_with_reciprocal_sum_gt_2'] for r in results.values()
            if r['complete_for_stated_size_and_prime_ceiling']),
        'qualifying_supports_in_partial_pieces': sum(
            r['supports_with_reciprocal_sum_gt_2'] for r in results.values()
            if not r['complete_for_stated_size_and_prime_ceiling']),
        'elapsed_seconds': round(time.monotonic() - started, 6),
        'solutions': [s for r in results.values() for s in r['solutions']],
        'piece_manifest': [
            {'size': job[0], 'largest': job[1], 'second_largest': job[2],
             'status': states[job],
             'complete': results[job]['complete_for_stated_size_and_prime_ceiling'] if job in results else False,
             'file': f'shard_k{job[0]}_r{job[1]}_q{job[2]}.json' if job in results else None}
            for job in jobs],
        'scope_note': 'Disjoint pieces cover new largest primes above 349. Uses retained complete results for smaller cases and the 60-prime ceiling 1000. Exact computation, not a Lean proof.',
    }
    (ROOT / f'extension_summary_{args.target}.json').write_text(json.dumps(summary, indent=2) + '\n')
    display = {key: value for key, value in summary.items() if key != 'piece_manifest'}
    print(json.dumps(display, indent=2), flush=True)


if __name__ == '__main__':
    main()
