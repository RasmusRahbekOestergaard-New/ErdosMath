#!/usr/bin/env python3
"""Exact finite calculations in the written 125-primes-per-side proof.

All assertions use integers or fractions.Fraction. Decimal numbers are
display-only. This program does not sample candidate pairs or claim a
fully formalized Lean theorem for arbitrary finite prime sets.
"""
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


root = Path(__file__).resolve().parent
data = json.loads((root / 'exact_bounds.json').read_text())
odd = [n for n in range(3, 1598) if prime(n)]
assert len(odd) == len(set(odd)) == 250
assert odd == data['first_250_odd_primes'] and odd[-1] == 1597
m = prod(odd)
n = sum(m // p for p in odd)
s = sum((Fraction(1, p) for p in odd), Fraction())
assert s == Fraction(n, m)
assert str(m) == data['prime_product']
assert str(n) == data['prime_numerator_over_product']
assert n * 1000 < 1764 * m
assert s < 2

# Every odd prime is 3, 5, or is divisible by none of 2, 3, 5.
# This deliberately larger sequence gives an independent upper bound.
wheel = [n for n in range(3, 932)
         if n in (3, 5) or all(n % d for d in (2, 3, 5))]
assert len(wheel) == len(set(wheel)) == 250
assert wheel == data['sieve_candidates'] and wheel[-1] == 931
wm = prod(wheel)
wn = sum(wm // p for p in wheel)
ws = sum((Fraction(1, p) for p in wheel), Fraction())
assert ws == Fraction(wn, wm)
assert str(wm) == data['sieve_product']
assert str(wn) == data['sieve_numerator_over_product']
assert wn * 20 < 39 * wm
assert ws < Fraction(39, 20) < 2

print('First 250 odd primes end at', odd[-1])
print('Their reciprocal sum:', float(s), '(display approximation)')
print('Exact bound verified: sum < 1764/1000 < 2')
print('Independent sieve bound:', float(ws), '(display approximation)')
print('Exact bound verified: sieve sum < 39/20 < 2')
print('See PROOF.md for why these finite bounds exclude all 125/125 prime pairs.')
