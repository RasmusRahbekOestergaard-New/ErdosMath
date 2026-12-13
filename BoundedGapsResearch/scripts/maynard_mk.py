"""Lower bounds for Maynard's M_k via symmetric polynomial test functions.

F = sum_{a+2b<=d} c_{a,b} (1-P1)^a P2^b on the simplex R_k = {t_i>=0, sum t_i<=1},
with P1 = sum t_i, P2 = sum t_i^2 (Maynard 2015, Section 7/8).
M_k >= max_c (k * J(F)) / I(F), a generalised Rayleigh quotient.

Uses the exact simplex integral
  int_{R_k} (1-P1)^a prod t_i^{e_i} dt = a! prod e_i! / (k + a + sum e_i)!.
All Gram entries are computed as exact rationals, then the eigenproblem is
solved in mpmath at high precision.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
import mpmath as mp

mp.mp.dps = 400


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


@lru_cache(maxsize=None)
def int_P2pow(k, a, b):
    """int_{R_k} (1-P1)^a P2^b, exact."""
    total = Fraction(0)
    for lam in partitions(b):
        l = len(lam)
        if l > k:
            continue
        # number of compositions of b into k parts with multiset lam
        mult = {}
        for p in lam:
            mult[p] = mult.get(p, 0) + 1
        cnt = factorial(k) // factorial(k - l)
        for m in mult.values():
            cnt //= factorial(m)
        multinom = factorial(b)
        prod2 = 1
        for p in lam:
            multinom //= factorial(p)
            prod2 *= factorial(2 * p)
        total += Fraction(cnt * multinom * factorial(a) * prod2, factorial(k + a + 2 * b))
    return total


def basis(d):
    return [(a, b) for b in range(d // 2 + 1) for a in range(d - 2 * b + 1)]


def gram_I(k, B):
    n = len(B)
    M = [[None] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(B):
        for j, (a2, b2) in enumerate(B):
            if j < i:
                M[i][j] = M[j][i]
                continue
            M[i][j] = int_P2pow(k, a1 + a2, b1 + b2)
    return M


def inner(a, b):
    """int_0^{1-s} (1-s-t)^a (q+t^2)^b dt as dict {(A,B): coeff} meaning (1-s)^A q^B."""
    out = {}
    for j in range(b + 1):
        A = a + 2 * j + 1
        c = Fraction(comb(b, j) * factorial(a) * factorial(2 * j), factorial(a + 2 * j + 1))
        out[(A, b - j)] = out.get((A, b - j), 0) + c
    return out


def gram_J(k, B):
    n = len(B)
    inn = [inner(a, b) for (a, b) in B]
    M = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = Fraction(0)
            for (A1, B1), c1 in inn[i].items():
                for (A2, B2), c2 in inn[j].items():
                    s += c1 * c2 * int_P2pow(k - 1, A1 + A2, B1 + B2)
            M[i][j] = M[j][i] = k * s
    return M


def best_ratio(k, d):
    B = basis(d)
    I = gram_I(k, B)
    J = gram_J(k, B)
    n = len(B)
    Im = mp.matrix([[mp.mpf(I[i][j].numerator) / I[i][j].denominator for j in range(n)] for i in range(n)])
    Jm = mp.matrix([[mp.mpf(J[i][j].numerator) / J[i][j].denominator for j in range(n)] for i in range(n)])
    L = mp.cholesky(Im)
    Li = mp.inverse(L)
    C = Li * Jm * Li.T
    C = (C + C.T) / 2
    E, Q = mp.eigsy(C)
    return max(E[i] for i in range(n))


if __name__ == "__main__":
    k = int(sys.argv[1]); d = int(sys.argv[2])
    print(k, d, mp.nstr(best_ratio(k, d), 12))
