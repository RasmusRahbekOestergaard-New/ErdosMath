"""Lower bounds for Polymath8b's M_{k,eps} (the "epsilon trick" enlarged support).

M_{k,eps} = sup_F  sum_i J_{i,1-eps}(F) / I(F),   F supported on (1+eps) R_k,
  I(F)          = int_{(1+eps) R_k} F^2,
  J_{i,1-eps}(F) = int_{(1-eps) R_{k-1}} ( int_0^{1+eps-s} F dt_i )^2      (s = sum of the other t_j).
Polymath8b Thm 3.9/3.11: for 0 <= eps < 1/(k-1), a level of distribution theta (EH[theta]) and
M_{k,eps} > 2m/theta give DHL[k,m+1].  (M_{50,1/25} > 4 with theta = 1/2 is the 246 result.)

Test functions F = sum c_{a,b} (1+eps-P1)^a P2^b, a+2b <= d.  Exact rational Gram matrices via
  int_{c R_k} (c-P1)^a prod t_i^{e_i} = c^{k+a+sum e} a! prod e_i! / (k+a+sum e)!,
and (c1 - s)^A = sum_j C(A,j) (c1-c2)^{A-j} (c2-s)^j  with c1 = 1+eps, c2 = 1-eps.
The generalised eigenproblem is solved in mpmath (400 digits); the result is a numerical
lower bound for M_{k,eps} (rigorous up to the eigen-solver, which is not interval arithmetic).
"""
import sys
from fractions import Fraction
from math import comb
import mpmath as mp
from maynard_mk import int_P2pow, basis, inner

mp.mp.dps = 400


def grams(k, d, eps):
    eps = Fraction(eps)
    c1, c2 = 1 + eps, 1 - eps
    B = basis(d)
    n = len(B)
    I = [[None] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(B):
        for j, (a2, b2) in enumerate(B):
            a, b = a1 + a2, b1 + b2
            I[i][j] = c1 ** (k + a + 2 * b) * int_P2pow(k, a, b)
    cache = {}

    def outer(A, Bq):  # int_{c2 R_{k-1}} (c1 - s)^A q^Bq
        if (A, Bq) not in cache:
            t = Fraction(0)
            for j in range(A + 1):
                t += comb(A, j) * (c1 - c2) ** (A - j) * c2 ** (k - 1 + j + 2 * Bq) * int_P2pow(k - 1, j, Bq)
            cache[(A, Bq)] = t
        return cache[(A, Bq)]

    inn = [inner(a, b) for (a, b) in B]
    J = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = Fraction(0)
            for (A1, B1), x in inn[i].items():
                for (A2, B2), y in inn[j].items():
                    s += x * y * outer(A1 + A2, B1 + B2)
            J[i][j] = J[j][i] = k * s
    return I, J


def best_ratio_eps(k, d, eps):
    I, J = grams(k, d, eps)
    n = len(I)
    f = lambda M: mp.matrix([[mp.mpf(M[i][j].numerator) / M[i][j].denominator for j in range(n)] for i in range(n)])
    L = mp.cholesky(f(I))
    Li = mp.inverse(L)
    C = Li * f(J) * Li.T
    C = (C + C.T) / 2
    E, _ = mp.eigsy(C)
    return max(E[i] for i in range(n))


if __name__ == "__main__":
    k = int(sys.argv[1]); d = int(sys.argv[2])
    for e in sys.argv[3].split(','):
        print(k, d, e, mp.nstr(best_ratio_eps(k, d, Fraction(e)), 10), flush=True)
