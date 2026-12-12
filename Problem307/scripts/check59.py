# For every set R of 59 primes with sum 1/r > 2, test whether N +- 2M are both squares,
# where M = prod R and N = sum M/r. This is necessary for a split R = P u Q with
# (sum_P 1/p)(sum_Q 1/q) = 1.
from fractions import Fraction
from math import isqrt, prod
from sympy import primerange
k = 59
P = list(primerange(2, 797))
inv = [1.0 / p for p in P]
sets = []
def dfs(i, chosen, s):
    need = k - chosen
    if need == 0:
        sets.append(tuple(chosen_list)); return
    while i < len(P):
        if s + sum(inv[i:i + need]) <= 2 - 1e-9:
            return
        chosen_list.append(P[i]); dfs(i + 1, chosen + 1, s + inv[i]); chosen_list.pop()
        i += 1
chosen_list = []
dfs(0, 0, 0.0)
exact = [R for R in sets if sum(Fraction(1, r) for r in R) > 2]
print("candidates (float):", len(sets), "exact sum > 2:", len(exact))
def is_sq(n): return n >= 0 and isqrt(n) ** 2 == n
hits = 0
for R in exact:
    M = prod(R); N = sum(M // r for r in R)
    if is_sq(N + 2 * M) and is_sq(N - 2 * M):
        hits += 1; print("HIT", R)
print("sets passing the square test:", hits)
