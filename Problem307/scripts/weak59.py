# Weakened (pairwise-coprime) version, 59 elements, 1 not allowed.
# Elements of P u Q are pairwise coprime (see notes.md), so their least prime factors are
# 59 distinct primes R with sum_R 1/p >= sum 1/s > 2.  An element with least prime p is
# either p or a composite s >= p^2, losing at least 1/p - 1/p^2 of reciprocal sum.
# For every R we list all ways to replace primes by composites keeping sum > 2, and apply
# the square test: N +- 2M must be squares, M = prod S, N = sum M/s  (N +- 2M = (Y +- X)^2).
from fractions import Fraction
from math import prod, isqrt
from sympy import primerange, factorint
k = 59
L = list(primerange(2, 797))   # 58 smallest primes sum to 1.99874, so a 59th prime is < 794
inv = [1.0 / p for p in L]
sets = []
def dfs(i, chosen, s):
    need = k - len(chosen)
    if need == 0:
        sets.append(tuple(chosen)); return
    while i < len(L):
        if s + sum(inv[i:i + need]) <= 2 - 1e-9: return
        chosen.append(L[i]); dfs(i + 1, chosen, s + inv[i]); chosen.pop(); i += 1
dfs(0, [], 0.0)
exact = [R for R in sets if sum(Fraction(1, r) for r in R) > 2]
print("59-prime sets with sum > 2:", len(exact))
def is_sq(n): return n >= 0 and isqrt(n) ** 2 == n
ext = 0; hits = 0
for R in exact:
    slack = sum(Fraction(1, r) for r in R) - 2
    # composites possible for p only if 1/p - 1/p^2 < slack
    cand = {}
    for p in R:
        if Fraction(1, p) - Fraction(1, p * p) < slack:
            hi = 1 / (Fraction(1, p) - slack)          # need s < hi
            opts = []
            for s in range(p * p, int(hi) + 1):
                if Fraction(1, s) <= Fraction(1, p) - slack: continue
                f = factorint(s)
                if min(f) == p and all(q == p or q not in R for q in f): opts.append(s)
            if opts: cand[p] = opts
    # enumerate replacements (losses must sum to < slack)
    items = list(cand.items())
    def rec(j, S, loss):
        global ext, hits
        if j == len(items):
            if S == list(R): return
            ext += 1
            M = prod(S); N = sum(M // s for s in S)
            if is_sq(N + 2 * M) and is_sq(N - 2 * M):
                hits += 1; print("HIT", S)
            return
        p, opts = items[j]
        rec(j + 1, S, loss)
        for s in opts:
            l = loss + Fraction(1, p) - Fraction(1, s)
            if l < slack: rec(j + 1, [s if x == p else x for x in S], l)
    rec(0, list(R), Fraction(0))
print("weakened 59-sets with a composite element:", ext, " passing square test:", hits)
