"""Maynard-Tao simplex model of the signed-minorant / "one-hit" criterion (Glazer et al., Dec 2026).

Setting (units of log R, R = x^{theta/2}, theta = level of distribution of the primes):
  F  = long sieve function, supported on c1 * R_k, c1 = 1 + eps
  U  = short sieve function, supported on c2 * R_k, c2 = 1 - eps      (c1 + c2 = 2, c2 <= 1)
so every prime-side product F*U or U*U has modulus <= x^theta and is evaluated by the level-theta
hypothesis alone (theta = 1/2 is Bombieri-Vinogradov); the integer side has modulus <= x^{c1 theta} < x.
Pointwise inequality used (H = 2 F U - U^2 is the score at a prime hit):
     D := (alpha F + beta U)^2 >= H   and  D >= 0   whenever  alpha^2 + 2 alpha beta >= 1,
so  sum_n (r(n) H(n) - D(n)) > 0  forces two primes.  Asymptotically this reads
     (theta/2) * [ 2 J(F,U) - J(U,U) ]  >  || alpha F + beta U ||^2 ,
     J(F,U) = sum_i int_{R^{k-1}} (int F dt_i)(int U dt_i).
We report  M = sup [2J(F,U) - J(U,U)] / ||alpha F + beta U||^2  (criterion: M > 2/theta), next to
  M_k (plain simplex) and Polymath8b's M_{k,eps} (per-site truncation), same polynomial basis.
Also the two-square constant-V form of the 158 manuscript, D = (F - vR)^2 + (vF)^2, R = F - U.

All Gram matrices are exact rationals; the reported numbers are exact Rayleigh quotients of a
rational vector (lower bounds for the sup over the basis), rounded down.
Usage: onehit_model.py k d eps
"""
import sys
from fractions import Fraction
from math import comb, factorial
from flint import fmpq, fmpq_mat, arb_mat, acb_mat, ctx, fmpz
from mk_sym import S, basis, certified_ratio


def blocks(k, d, eps):
    eps = Fraction(eps)
    c1, c2 = 1 + eps, 1 - eps
    B = [(a, lam) for (a, lam) in basis(d) if len(lam) <= k]
    n = len(B)

    def simp(kk, c, A, l1, l2):          # int_{c R_kk} (c-P1)^A m_l1 m_l2
        w = sum(l1) + sum(l2)
        return c ** (kk + A + w) * Fraction(factorial(A) * S(kk, l1, l2), factorial(kk + A + w))

    def cross(kk, A1, A2, l1, l2):       # int_{c2 R_kk} (c1-P1)^A1 (c2-P1)^A2 m_l1 m_l2
        t = Fraction(0)
        for j in range(A1 + 1):
            t += comb(A1, j) * (c1 - c2) ** (A1 - j) * simp(kk, c2, j + A2, l1, l2)
        return t

    def inner(a, lam):                   # int_0^{c-s} (c-s-t)^a m_lam(t',t) dt = sum coef (c-s)^A m_lam'(t')
        terms = []
        if len(lam) <= k - 1:
            terms.append((a + 1, lam, Fraction(1, a + 1)))
        for p in sorted(set(lam)):
            j = lam.index(p)
            terms.append((a + p + 1, lam[:j] + lam[j + 1:], Fraction(factorial(a) * factorial(p), factorial(a + p + 1))))
        return terms

    inn = [inner(a, lam) for (a, lam) in B]
    Z = lambda: [[Fraction(0)] * n for _ in range(n)]
    IFF, IFU, IUU, JFU, JUU = Z(), Z(), Z(), Z(), Z()
    for i, (a1, l1) in enumerate(B):
        for j, (a2, l2) in enumerate(B):
            IFU[i][j] = cross(k, a1, a2, l1, l2)                       # F_i (c1 basis) vs U_j (c2 basis)
            s = Fraction(0)
            for (A1, m1, x) in inn[i]:
                for (A2, m2, y) in inn[j]:
                    s += x * y * cross(k - 1, A1, A2, m1, m2)
            JFU[i][j] = k * s
            if j >= i:
                IFF[i][j] = IFF[j][i] = simp(k, c1, a1 + a2, l1, l2)
                IUU[i][j] = IUU[j][i] = simp(k, c2, a1 + a2, l1, l2)
                s = Fraction(0)
                for (A1, m1, x) in inn[i]:
                    for (A2, m2, y) in inn[j]:
                        s += x * y * simp(k - 1, c2, A1 + A2, m1, m2)
                JUU[i][j] = JUU[j][i] = k * s
    q = lambda M: fmpq_mat(n, n, [fmpq(x.numerator, x.denominator) for row in M for x in row])
    return n, q(IFF), q(IFU), q(IUU), q(JFU), q(JUU)


def block(n, a, b, c, d):
    M = fmpq_mat(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            M[i, j] = a[i, j]; M[i, n + j] = b[i, j]; M[n + i, j] = c[i, j]; M[n + i, n + j] = d[i, j]
    return M


def top_pencil(A, Bm, prec=1200):
    """exact Rayleigh quotient x^T A x / x^T B x for an approximate top eigenvector of B^{-1}A (B pos. def.)"""
    N = A.nrows()
    ctx.prec = prec
    X = arb_mat(Bm).solve(arb_mat(A))
    E, V = acb_mat(X).eig(right=True)
    best = max(range(N), key=lambda i: float(E[i].real.mid()))
    v = [V[i, best].real.mid() for i in range(N)]
    sc = max(abs(t) for t in v)
    xs = []
    for t in v:
        f = ((t / sc) * (fmpz(2) ** 300)).floor().mid()
        m, e = f.man_exp()
        xs.append(fmpq(m * fmpz(2) ** int(e), fmpz(2) ** 300))
    x = fmpq_mat(N, 1, xs)
    den = (x.transpose() * Bm * x)[0, 0]
    assert den > 0
    return (x.transpose() * A * x)[0, 0] / den, x


def fl(r, dig=8):
    return int((r.p * 10 ** dig) // r.q) / 10 ** dig


if __name__ == "__main__":
    k = int(sys.argv[1]); d = int(sys.argv[2]); eps = Fraction(sys.argv[3])
    n, IFF, IFU, IUU, JFU, JUU = blocks(k, d, eps)
    zero = fmpq_mat(n, n)
    A = block(n, zero, JFU, JFU.transpose(), -1 * JUU)
    print(f"k={k} d={d} eps={eps} basis={n} per function", flush=True)
    print(f"  plain M_k                 >= {fl(certified_ratio(k, d, 0)[1])}", flush=True)
    print(f"  Polymath M_(k,eps)        >= {fl(certified_ratio(k, d, eps)[1])}", flush=True)
    # alpha = 1, beta = 0 (classical weight F^2, common-U signed minorant): eliminate U exactly
    K = JFU * JUU.inv() * JFU.transpose()
    ctx.prec = 1200
    X = arb_mat(IFF).solve(arb_mat(K))
    Y = X
    for _ in range(14):
        Y = Y * Y
        Y = Y / max(abs(Y[i, j].mid()) for i in range(n) for j in range(n))
    v = Y * arb_mat(n, 1, [1] * n)
    sc = max(abs(v[i, 0].mid()) for i in range(n))
    xs = []
    for i in range(n):
        m, e = ((v[i, 0].mid() / sc) * (fmpz(2) ** 300)).floor().mid().man_exp()
        xs.append(fmpq(m * fmpz(2) ** int(e), fmpz(2) ** 300))
    f = fmpq_mat(n, 1, xs)
    r0 = (f.transpose() * K * f)[0, 0] / (f.transpose() * IFF * f)[0, 0]
    u = JUU.inv() * JFU.transpose() * f
    pp = (f.transpose() * IFF * f)[0, 0]; qq = (f.transpose() * IFU * u)[0, 0]; rr = (u.transpose() * IUU * u)[0, 0]
    print(f"  common-U minorant, D=F^2  >= {fl(r0)}   [<F,R>/|F|^2 = {float((pp - qq) / pp):.3e}, |R|^2/|F|^2 = {float((pp - 2 * qq + rr) / pp):.4f}]", flush=True)
    for alpha in [Fraction(9, 10), Fraction(11, 10)]:
        beta = (1 - alpha ** 2) / (2 * alpha)
        al, be = fmpq(alpha.numerator, alpha.denominator), fmpq(beta.numerator, beta.denominator)
        Bm = block(n, al * al * IFF, al * be * IFU, al * be * IFU.transpose(), be * be * IUU)
        r, _ = top_pencil(A, Bm)
        print(f"  one-hit, D=(aF+bU)^2, a={alpha} >= {fl(r)}", flush=True)
    for vv in [Fraction(1, 10), Fraction(26, 100)]:
        a_, b_, c_ = 1 - 2 * vv + 2 * vv * vv, vv - vv * vv, vv * vv
        cv = lambda t: fmpq(t.numerator, t.denominator)
        Bm = block(n, cv(a_) * IFF, cv(b_) * IFU, cv(b_) * IFU.transpose(), cv(c_) * IUU)
        r, _ = top_pencil(A, Bm)
        print(f"  two-square const V={vv}: D=(F-vR)^2+(vF)^2 >= {fl(r)}", flush=True)
