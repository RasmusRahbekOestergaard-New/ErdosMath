# Case 2 of |S| = 60: S = R u {r}, r = max S, R one of the 49,961 sets of 59 primes with
# sum_R 1/p > 2 (r is then unbounded).  The square test needs
#     r*alpha + M' = square  and  r*beta + M' = square,   alpha = N' + 2M', beta = N' - 2M'.
# If a prime l divides alpha (or beta), then r*alpha + M' == M' (mod l) for EVERY r, so if
# M' is a non-residue mod l the base R is impossible for all r at once.
# (gcd(alpha, M') = gcd(N', M') = 1, so l does not divide M'.)
# This script finds, for each base, the prime factors of alpha and beta below LIMIT and
# reports which bases are killed this way.  For the unfactored cofactor C of alpha (or beta),
# Jacobi(M', C) = -1 already proves that such an l exists.
import sys, gmpy2
from gmpy2 import mpz
from fractions import Fraction
from sympy import primerange
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
k = 59
L = list(primerange(2, 797)); inv = [1.0 / p for p in L]
bases = []
def dfs(i, ch, s):
    need = k - len(ch)
    if need == 0:
        bases.append(tuple(ch)); return
    while i < len(L):
        if s + sum(inv[i:i + need]) <= 2 - 1e-9: return
        ch.append(L[i]); dfs(i + 1, ch, s + inv[i]); ch.pop(); i += 1
dfs(0, [], 0.0)
bases = [R for R in bases if sum(Fraction(1, r) for r in R) > 2]
assert len(bases) == 49961
# primorial chunks for fast trial division
P = list(primerange(3, LIMIT)); chunks = []
for j in range(0, len(P), 500):
    ps = P[j:j + 500]; prod = mpz(1)
    for p in ps: prod *= p
    chunks.append((prod, ps))
def small_factors(n):
    out = []
    for prod, ps in chunks:
        g = gmpy2.gcd(n, prod)
        if g > 1: out += [p for p in ps if g % p == 0]
    return out
def killer(M, N):
    a, b = N + 2 * M, N - 2 * M
    for name, c in (("alpha", a), ("beta", b)):
        # powers of 2: r*c + M == M (mod 2^v), need M a square mod 2^v
        v = gmpy2.bit_scan1(c)
        for e in range(1, min(v, 3) + 1):
            if all((x * x - M) % (1 << e) for x in range(1 << e)):
                return (name, 2 ** e)
        c_odd = c >> v
        for l in small_factors(c_odd):
            if gmpy2.jacobi(M, l) == -1:
                return (name, l)
            while c_odd % l == 0: c_odd //= l
        # unfactored cofactor: Jacobi symbol -1 means some prime factor l of it has
        # (M'/l) = -1, which kills the base just the same (without knowing l)
        if c_odd > 1 and gmpy2.jacobi(M, c_odd) == -1:
            return (name, "cofactor")
    return None
killed = 0; surv = []
from collections import Counter
cnt = Counter()
for R in bases:
    M = mpz(1)
    for p in R: M *= p
    N = sum(M // p for p in R)
    kl = killer(M, N)
    if kl: killed += 1; cnt[kl[1]] += 1
    else: surv.append(R)
print(f"LIMIT {LIMIT}: killed {killed} of {len(bases)}, survivors {len(surv)}")
print("most common killing primes:", cnt.most_common(10))
with open("../data/case2_after_trial.txt", "w") as f:
    for R in surv: f.write(" ".join(map(str, R)) + "\n")
