#!/usr/bin/env python3
"""Generate distinct, explicitly biased core unions for reproducible sampling."""
import json
from math import isqrt
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parent
SEED = 307125126
CONFIGS = [(500, 30), (500, 60), (1000, 40), (1000, 70),
           (2000, 56), (2000, 80), (5000, 60), (5000, 90)]


def primes_through(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            count = (n - p * p) // p + 1
            sieve[p * p:n + 1:p] = b'\x00' * count
    return [p for p in range(2, n + 1) if sieve[p]]


def main():
    ps = primes_through(60000)
    rng = random.Random(SEED)
    seen = set()

    def union(cid):
        pool, anchor = CONFIGS[cid]
        while True:
            selected = tuple(sorted(ps[:anchor] + rng.sample(ps[anchor:pool], 250 - anchor)))
            if selected not in seen:
                seen.add(selected)
                return selected

    metadata = {'seed': SEED, 'random_unions': 1600, 'steps_per_random_union': 2500,
                'guided_unions': 16, 'all_input_unions_distinct': True,
                'configs': [{'id': i, 'pool_size': p, 'anchor_count': a,
                             'largest_pool_prime': ps[p - 1]} for i, (p, a) in enumerate(CONFIGS)],
                'scope': 'Disjoint cores P,Q0 of 125 primes each; 2 is assigned to P. The missing prime would make Q size 126. Anchored sampling is not exhaustive.'}
    with (ROOT / 'random_unions.txt').open('w') as f:
        for i in range(metadata['random_unions']):
            cid = i % len(CONFIGS)
            pool, anchor = CONFIGS[cid]
            values = union(cid)
            f.write(' '.join(map(str, [i, cid, pool, anchor, *values])) + '\n')
    guided = []
    for cid, (pool, anchor) in enumerate(CONFIGS):
        for branch in ['lower', 'upper']:
            guided.append({'id': len(guided), 'config': cid, 'pool_size': pool,
                           'anchor_count': anchor, 'branch': branch,
                           'primes': list(union(cid))})
    (ROOT / 'guided_unions.json').write_text(json.dumps(guided, indent=2) + '\n')
    (ROOT / 'input_metadata.json').write_text(json.dumps(metadata, indent=2) + '\n')
    assert len(seen) == 1616
    print('Generated 1600 random-walk unions and 16 distinct guided unions.')
    print('Largest pool prime:', ps[4999])


if __name__ == '__main__':
    main()
