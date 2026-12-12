from fractions import Fraction
from math import prod
from sympy import primerange
exec(open('check59.py').read().split("def is_sq")[0])  # reuse enumeration -> `exact`
first = list(primerange(2, 300))[:59]
core = set.intersection(*map(set, exact))
print("core size", len(core), "core = first k primes?", sorted(core) == first[:len(core)])
missing = sorted(set(first) - core)
print("first-59 primes not in core:", missing)
extra = sorted(set().union(*map(set, exact)) - set(first))
print("primes beyond 277 used:", len(extra), extra[:5], "...", extra[-3:])
from collections import Counter
print("how many of the first 59 are dropped:", Counter(len(set(first)-set(R)) for R in exact))
# mod 8 test: N = 5 mod 8 needed
def N_mod(R, m): M = prod(R); return (sum(M//r for r in R)) % m
print("N mod 8 distribution:", Counter(N_mod(R, 8) for R in exact))
