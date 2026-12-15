"""Lower bounds for Maynard's M_k and Polymath8b's M_{k,eps} with a much richer symmetric basis
than maynard_mk.py, and an EXACT rational certificate of the bound.

Basis (as in Polymath8b, Section 7):  F = sum c_{a,lam} (1+eps-P1)^a m_lam(t),
  m_lam = monomial symmetric polynomial, lam a partition into EVEN parts, a + |lam| <= d.
  I(F)  = int_{(1+eps) R_k} F^2
  J(F)  = int_{(1-eps) R_{k-1}} ( int_0^{1+eps-s} F dt_k )^2 ,   M_{k,eps} >= k J(F)/I(F).
eps = 0 is Maynard's M_k.  Criterion (Polymath8b Thm 3.11): level theta and M_{k,eps} > 2/theta,
0 <= eps < 1/(k-1), give DHL[k,2].

Method: exact rational Gram matrices (python-flint fmpq); an approximate top eigenvector is found
in ball arithmetic, rounded to rationals c, and the reported bound is the EXACT rational
k c^T J c / c^T I c evaluated in fmpq (so it is a rigorous lower bound for sup over the basis,
given the integral formulas; I is positive definite as a Gram matrix so the quotient is legitimate).
Usage: mk_sym.py k d eps[,eps...]
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from flint import fmpq, fmpq_mat, arb_mat, ctx, fmpz


def even_partitions(n, maxpart=None):
    """partitions of n into even parts (n even)"""
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    p = min(n, maxpart)
    p -= p % 2
    while p >= 2:
        for rest in even_partitions(n - p, p):
            yield (p,) + rest
        p -= 2


def nperm(lam, k):
    """number of distinct exponent vectors in k variables with nonzero multiset lam"""
    l = len(lam)
    if l > k:
        return 0
    c = factorial(k) // factorial(k - l)
    for v in set(lam):
        c //= factorial(lam.count(v))
    return c


@lru_cache(maxsize=None)
def S(k, lam, mu):
    """sum over pairs (alpha,beta) of exponent vectors of types lam, mu in k variables of
    prod_i (alpha_i+beta_i)!   -- so that
    int_{R_k} (1-P1)^a m_lam m_mu = a! S / (k + a + |lam| + |mu|)!"""
    l = len(lam)
    if l > k:
        return 0
    tot = 0

    def rec(i, rem, prod):
        nonlocal tot
        if i == l:
            r = len(rem)
            if r > k - l:
                return
            cnt = factorial(k - l) // factorial(k - l - r)
            pr = prod
            for v in set(rem):
                cnt //= factorial(rem.count(v))
            for v in rem:
                pr *= factorial(v)
            tot += cnt * pr
            return
        rec(i + 1, rem, prod * factorial(lam[i]))
        for v in sorted(set(rem)):
            j = rem.index(v)
            rec(i + 1, rem[:j] + rem[j + 1:], prod * factorial(lam[i] + v))

    rec(0, tuple(mu), 1)
    return nperm(lam, k) * tot


def basis(d):
    B = []
    for n in range(0, d + 1, 2):
        for lam in even_partitions(n):
            for a in range(d - n + 1):
                B.append((a, lam))
    return B


def grams(k, d, eps):
    eps = Fraction(eps)
    c1, c2 = 1 + eps, 1 - eps
    B = [(a, lam) for (a, lam) in basis(d) if len(lam) <= k]
    n = len(B)
    I = [[None] * n for _ in range(n)]
    for i, (a1, l1) in enumerate(B):
        for j in range(i, n):
            a2, l2 = B[j]
            a = a1 + a2; w = sum(l1) + sum(l2)
            v = c1 ** (k + a + w) * Fraction(factorial(a) * S(k, l1, l2), factorial(k + a + w))
            I[i][j] = I[j][i] = v
    # inner integrals
    inn = []
    for (a, lam) in B:
        terms = []
        if len(lam) <= k - 1:
            terms.append((a + 1, lam, Fraction(1, a + 1)))
        for p in sorted(set(lam)):
            j = lam.index(p)
            terms.append((a + p + 1, lam[:j] + lam[j + 1:], Fraction(factorial(a) * factorial(p), factorial(a + p + 1))))
        inn.append(terms)
    cache = {}

    def outer(A, l1, l2):
        if l1 > l2:
            l1, l2 = l2, l1
        key = (A, l1, l2)
        if key not in cache:
            w = sum(l1) + sum(l2)
            s = S(k - 1, l1, l2)
            t = Fraction(0)
            if s:
                if eps == 0:
                    t = Fraction(factorial(A) * s, factorial(k - 1 + A + w))
                else:
                    for j in range(A + 1):
                        t += comb(A, j) * (c1 - c2) ** (A - j) * c2 ** (k - 1 + j + w) * Fraction(factorial(j) * s, factorial(k - 1 + j + w))
            cache[key] = t
        return cache[key]

    J = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = Fraction(0)
            for (A1, l1, x) in inn[i]:
                for (A2, l2, y) in inn[j]:
                    s += x * y * outer(A1 + A2, l1, l2)
            J[i][j] = J[j][i] = k * s
    return B, I, J


def certified_ratio(k, d, eps, prec=3000):
    B, I, J = grams(k, d, eps)
    n = len(B)
    q = lambda M: fmpq_mat(n, n, [fmpq(x.numerator, x.denominator) for row in M for x in row])
    Iq, Jq = q(I), q(J)
    ctx.prec = prec
    X = arb_mat(Iq).solve(arb_mat(Jq))          # I^{-1} J
    # power iteration with shift-free squaring: top eigenvalue is positive and dominant
    Y = X
    for _ in range(14):                           # Y ~ X^(2^14), renormalised
        Y = Y * Y
        m = max(abs(Y[i, j].mid()) for i in range(n) for j in range(n))
        Y = Y / m
    v = Y * arb_mat(n, 1, [1] * n)
    scale = max(abs(v[i, 0].mid()) for i in range(n))
    cvec = []
    for i in range(n):
        f = (v[i, 0].mid() / scale) * (fmpz(2) ** 600)
        cvec.append(fmpq(f.floor().mid().man_exp()[0] * fmpz(2) ** int(f.floor().mid().man_exp()[1]), fmpz(2) ** 600))
    c = fmpq_mat(n, 1, cvec)
    num = (c.transpose() * Jq * c)[0, 0]
    den = (c.transpose() * Iq * c)[0, 0]
    assert den > 0
    return n, num / den


if __name__ == "__main__":
    k = int(sys.argv[1]); d = int(sys.argv[2])
    for e in sys.argv[3].split(','):
        n, r = certified_ratio(k, d, Fraction(e))
        # print rounded DOWN to 8 decimals
        fl = (r.p * 10 ** 8) // r.q
        print(f"k={k} d={d} eps={e} basis={n} M_lower={int(fl) / 1e8:.8f}", flush=True)
