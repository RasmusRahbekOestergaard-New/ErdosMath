#!/usr/bin/env python3
"""Independent checks using separate products for P and Q0, not shared weights."""
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def independent(P, Q):
    assert len(P) == len(set(P)) == 125
    assert len(Q) == len(set(Q)) == 125 and not set(P) & set(Q)
    assert 2 in P and 2 not in Q
    a, b = prod(P), prod(Q)
    u = sum(a // p for p in P)
    v = sum(b // q for q in Q)
    den = a * b - u * v
    if den <= 0:
        return 'no_positive_completion', None
    num = u * b
    if num < 2 * den:
        return 'below_two', None
    floor, remainder = divmod(num, den)
    if remainder:
        return 'noninteger', (num, den, floor)
    if floor in P or floor in Q:
        return 'already_in_cores', (num, den, floor)
    # A true integer candidate requires a separate primality certificate.
    return 'fresh_integer', (num, den, floor)


def validate_example(w):
    outcome, result = independent(w['P'], w['Q_core'])
    assert result is not None
    num, den, floor = result
    r = Fraction(num, den)
    assert r == Fraction(int(w['required_r_numerator']), int(w['required_r_denominator']))
    assert floor == int(w['floor_required_r'])
    assert w['integer'] == (r.denominator == 1)
    # Independent Fraction reconstruction of both sums and exact identity.
    x = sum((Fraction(1, p) for p in w['P']), Fraction())
    y = sum((Fraction(1, q) for q in w['Q_core']), Fraction())
    assert r == x / (1 - x * y)
    assert x * (y + 1 / r) == 1
    return floor


def main():
    random_data = json.loads((ROOT / 'random_results.json').read_text())
    guided = json.loads((ROOT / 'guided_results.json').read_text())
    metadata = json.loads((ROOT / 'input_metadata.json').read_text())
    inputs = json.loads((ROOT / 'guided_unions.json').read_text())
    unions = []
    for line in (ROOT / 'random_unions.txt').read_text().splitlines():
        values = list(map(int, line.split()))
        assert len(values) == 254
        unions.append(tuple(values[4:]))
    unions += [tuple(row['primes']) for row in inputs]
    assert len(unions) == len(set(unions)) == 1616
    assert all(len(s) == len(set(s)) == 250 and s == tuple(sorted(s)) and s[0] == 2 for s in unions)
    distinct_values = set().union(*map(set, unions))
    assert all(prime(p) for p in distinct_values)
    assert max(distinct_values) <= 48611
    assert random_data['sample_plan_completed'] and guided['sample_plan_completed']
    rc = random_data['counts']
    assert rc['proposals'] == metadata['random_unions'] * metadata['steps_per_random_union'] == 4000000
    assert rc['distinct_core_pairs_checked'] + rc['duplicate_core_pairs'] == rc['proposals']
    assert rc['distinct_core_pairs_checked'] == rc['no_positive_completion'] + rc['required_r_below_two'] + rc['noninteger_required_r_ge_two'] + rc['integer_required_r_ge_two']
    for key in rc:
        assert rc[key] == sum(row['counts'][key] for row in random_data['per_config'])
    example_floors = []
    for row in random_data['per_config']:
        if row['largest_floor_example']:
            example_floors.append(validate_example(row['largest_floor_example']))
    actual_guided = 0
    guided_outcomes = {}
    input_by_id = {row['id']: row for row in inputs}
    for block in guided['blocks']:
        if 'skipped' in block:
            continue
        ps = input_by_id[block['id']]['primes']
        seen = set()
        for check in block['exact_core_checks']:
            mask = int(check['P_mask_hex'], 16)
            assert mask.bit_count() == 125 and mask & 1 and mask >> 250 == 0
            assert mask not in seen
            seen.add(mask)
            P = [p for j, p in enumerate(ps) if (mask >> j) & 1]
            Q = [p for j, p in enumerate(ps) if not (mask >> j) & 1]
            outcome, result = independent(P, Q)
            assert outcome == check['outcome'], (block['id'], outcome, check['outcome'])
            if result:
                assert result[2] == int(check['floor_required_r'])
            guided_outcomes[outcome] = guided_outcomes.get(outcome, 0) + 1
            actual_guided += 1
        if block['largest_floor_example']:
            example_floors.append(validate_example(block['largest_floor_example']))
    gc = guided['counts']
    assert actual_guided == gc['distinct_core_pairs_checked'] == 2026
    assert guided_outcomes.get('no_positive_completion', 0) == gc['no_positive_completion']
    assert guided_outcomes.get('noninteger', 0) == gc['noninteger_required_r_ge_two']
    assert gc['proposals'] == gc['distinct_core_pairs_checked'] + gc['duplicate_core_pairs']
    assert rc['integer_required_r_ge_two'] == gc['integer_required_r_ge_two'] == 0
    assert not random_data['probable_prime_candidates'] and not guided['probable_prime_candidates']
    total = rc['distinct_core_pairs_checked'] + gc['distinct_core_pairs_checked']
    assert total == 4001762
    summary = {
        'input_unions_distinct_and_prime_checked': 1616,
        'independent_guided_exact_core_checks': actual_guided,
        'saved_largest_examples_independently_fraction_checked': len(example_floors),
        'random_core_pairs': rc['distinct_core_pairs_checked'],
        'guided_core_pairs': gc['distinct_core_pairs_checked'],
        'total_distinct_core_pairs': total,
        'no_positive_completion': rc['no_positive_completion'] + gc['no_positive_completion'],
        'positive_required_r_noninteger': rc['noninteger_required_r_ge_two'] + gc['noninteger_required_r_ge_two'],
        'integer_candidates_ge_two': 0,
        'primality_tests_on_fresh_integer_candidates': 0,
        'largest_required_r_floor': str(max(example_floors)),
        'sampling_only_not_exhaustive': True,
    }
    (ROOT / 'validation_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
