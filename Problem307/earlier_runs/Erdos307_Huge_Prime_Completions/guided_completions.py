#!/usr/bin/env python3
"""Meet-in-the-middle sampling near the exact missing-prime boundary.

100-bit fixed-point weights select states; every selected state is then
checked with exact integers. Partial subset-sum states are NOT counted as
fully checked Erdos candidates. Distinct input unions are separate from
the native random-walk phase.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
import heapq
import json
from math import gcd, isqrt, prod
from pathlib import Path
import random
import time

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 100
SEED = 307125126
PAIRS = 36
KEEP = 128


def subsets(deltas):
    values = [(0, 0)]
    for i, delta in enumerate(deltas):
        values += [(s + delta, mask | (1 << i)) for s, mask in values]
    values.sort()
    return values


def main():
    inputs = json.loads((ROOT / 'guided_unions.json').read_text())
    started = time.monotonic()
    stats = {'proposals': 0, 'duplicate_core_pairs': 0, 'distinct_core_pairs_checked': 0,
             'no_positive_completion': 0, 'required_r_below_two': 0,
             'noninteger_required_r_ge_two': 0, 'integer_required_r_ge_two': 0,
             'integer_already_in_cores': 0, 'fresh_composite_integer': 0,
             'fresh_probable_prime_candidate': 0, 'subset_sum_states_generated': 0,
             'subset_sum_queries': 0, 'swap_scores_considered': 0}
    blocks, probable = [], []
    plan_complete = True
    for row in inputs:
        if time.monotonic() - started > 120:
            plan_complete = False
            break
        ps = row['primes']
        assert len(ps) == len(set(ps)) == 250 and ps == sorted(ps) and ps[0] == 2
        K = prod(ps)
        weights = [K // p for p in ps]
        H = sum(weights)
        if H <= 2 * K:
            blocks.append({'id': row['id'], 'skipped': 'Core mass is at most 2; no near-one roots.'})
            continue
        fixed = [SCALE // p for p in ps]
        delta = H * H - 4 * K * K
        root = isqrt(delta * SCALE * SCALE)
        if row['branch'] == 'lower':
            target = (H * SCALE - root) // (2 * K) - 256
        else:
            target = (H * SCALE + root) // (2 * K) + 2
        rng = random.Random(SEED + 100003 * row['id'])
        order = list(range(1, 250))
        rng.shuffle(order)
        P = {0, *order[:124]}
        Q = set(order[124:])
        seen = set()
        block_checks = []
        best = None

        def exact_check(indices, origin):
            nonlocal best
            stats['proposals'] += 1
            key = sum(1 << j for j in indices)
            if key in seen:
                stats['duplicate_core_pairs'] += 1
                return
            seen.add(key)
            assert len(indices) == 125 and 0 in indices
            stats['distinct_core_pairs_checked'] += 1
            X = sum(weights[j] for j in indices)
            den = K * K - X * (H - X)
            record = {'P_mask_hex': hex(key), 'origin': origin}
            if den <= 0:
                stats['no_positive_completion'] += 1
                record['outcome'] = 'no_positive_completion'
                block_checks.append(record)
                return
            num = X * K
            if num < 2 * den:
                stats['required_r_below_two'] += 1
                record['outcome'] = 'below_two'
                block_checks.append(record)
                return
            r, remainder = divmod(num, den)
            record['floor_required_r'] = str(r)
            if best is None or r > int(best['floor_required_r']):
                g = gcd(num, den)
                best = {'P': [p for j, p in enumerate(ps) if j in indices],
                        'Q_core': [p for j, p in enumerate(ps) if j not in indices],
                        'required_r_numerator': str(num // g),
                        'required_r_denominator': str(den // g),
                        'floor_required_r': str(r), 'integer': remainder == 0}
            if remainder:
                stats['noninteger_required_r_ge_two'] += 1
                record['outcome'] = 'noninteger'
            else:
                stats['integer_required_r_ge_two'] += 1
                if r in ps:
                    stats['integer_already_in_cores'] += 1
                    record['outcome'] = 'already_in_cores'
                else:
                    import sympy
                    if not sympy.isprime(r):
                        stats['fresh_composite_integer'] += 1
                        record['outcome'] = 'composite'
                    else:
                        stats['fresh_probable_prime_candidate'] += 1
                        record['outcome'] = 'prime_candidate_requires_certification'
                        possible = dict(best) if best and int(best['floor_required_r']) == r else {}
                        possible.update({'P': [p for j, p in enumerate(ps) if j in indices],
                                         'Q_core': [p for j, p in enumerate(ps) if j not in indices],
                                         'r': str(r), 'deterministic_below_2_64': r < 2**64})
                        probable.append(possible)
            block_checks.append(record)

        exact_check(P, 'initial')
        # A few best single swaps put the base near the desired boundary.
        current = sum(fixed[j] for j in P)
        for _ in range(12):
            old_gap = abs(current - target)
            choice = None
            for a in sorted(P - {0}):
                for b in sorted(Q):
                    stats['swap_scores_considered'] += 1
                    candidate = current - fixed[a] + fixed[b]
                    gap = abs(candidate - target)
                    if gap < old_gap:
                        old_gap, choice = gap, (a, b, candidate)
            if choice is None:
                break
            a, b, current = choice
            P.remove(a); P.add(b); Q.remove(b); Q.add(a)
            exact_check(P, 'greedy_swap')

        # Every pair can be flipped without changing either side's size.
        pa, qa = sorted(P - {0}), sorted(Q)
        rng.shuffle(pa); rng.shuffle(qa)
        pairs = list(zip(pa[:PAIRS], qa[:PAIRS]))
        deltas = [fixed[b] - fixed[a] for a, b in pairs]
        half = PAIRS // 2
        A, B = subsets(deltas[:half]), subsets(deltas[half:])
        stats['subset_sum_states_generated'] += len(A) + len(B)
        bsums = [x[0] for x in B]
        needed = target - current
        nearest = []
        for av, am in A:
            stats['subset_sum_queries'] += 1
            desired = needed - av
            if row['branch'] == 'lower':
                j = bisect_right(bsums, desired) - 1
            else:
                j = bisect_left(bsums, desired)
            if not 0 <= j < len(B):
                continue
            bv, bm = B[j]
            gap = abs(needed - av - bv)
            entry = (-gap, am, bm)
            if len(nearest) < KEEP:
                heapq.heappush(nearest, entry)
            elif gap < -nearest[0][0]:
                heapq.heapreplace(nearest, entry)
        for _, am, bm in sorted(nearest, reverse=True):
            flipmask = am | (bm << half)
            indices = set(P)
            for i, (a, b) in enumerate(pairs):
                if (flipmask >> i) & 1:
                    indices.remove(a); indices.add(b)
            exact_check(indices, 'meet_in_middle_selected')
        block = {'id': row['id'], 'config': row['config'], 'branch': row['branch'],
                 'pairs': PAIRS, 'partial_states': len(A) + len(B),
                 'exact_core_checks': block_checks, 'largest_floor_example': best}
        blocks.append(block)
        print(json.dumps({'block': row['id'], 'exact_checks_so_far': stats['distinct_core_pairs_checked'],
                          'largest_floor_in_block': best['floor_required_r'] if best else None,
                          'elapsed_seconds': round(time.monotonic() - started, 3)}), flush=True)
        del A, B, bsums
    assert stats['proposals'] == stats['duplicate_core_pairs'] + stats['distinct_core_pairs_checked']
    assert stats['distinct_core_pairs_checked'] == sum(stats[k] for k in [
        'no_positive_completion', 'required_r_below_two', 'noninteger_required_r_ge_two',
        'integer_required_r_ge_two'])
    assert stats['integer_required_r_ge_two'] == sum(stats[k] for k in [
        'integer_already_in_cores', 'fresh_composite_integer', 'fresh_probable_prime_candidate'])
    result = {'method': '36-pair meet-in-the-middle selection with exact final completion checks',
              'fixed_point_bits': 100, 'seed': SEED, 'sample_plan_completed': plan_complete,
              'elapsed_seconds': round(time.monotonic() - started, 6),
              'counts': stats, 'blocks': blocks, 'probable_prime_candidates': probable,
              'scope_note': 'Fixed-point subset sums select promising states only. Their implicit combinations are not counted as exact prime-pair checks. No bound is placed on the missing denominator. This is biased sampling, not an exhaustive search.'}
    (ROOT / 'guided_results.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
