"""Brute-force (mpmath, 30 digits) check of the stored one-probe site array C1 (insertion H) of cert_q_site.py,
written directly from (kernel:one) and the cap rule (kernel:cap) of the manuscript, not from the row table.
Compares Legendre coefficients a_l(c), l = 0..11, for chosen cells, frequency and angular indices."""
import sys, numpy as np, mpmath as mp
mp.mp.dps = 30
sitedir, numax = sys.argv[1], int(sys.argv[2])
den = np.load(f"{sitedir}/certq_den_{numax}.npy", mmap_mode='r')
Y = mp.mpf(2866) / 10000; RHO = mp.mpf(14825) / 100000; SMAX = mp.mpf(5735) / 10000
CG = mp.mpf('23.680632001327476'); BG = mp.mpf('12.950966720631120')
A = [mp.mpf(x) / 1000 for x in (18, 33, 47, 62, 77, 93, 110, 135, 148)]
Hc = [mp.mpf(x) / 10**6 for x in (28939, -22178, -33413, -13695, -7615, -2040, -57, 0, 0, 0)]
Lc = [mp.mpf(x) / 10**6 for x in (-6519, 1199, 5083, 7039, 6487, 5601, 4808, 3552, 2939, 1042)]
def cum(co):
    a = [mp.mpf(0)] + A
    h = [co[i + 1] / (a[i + 1] - a[i]) for i in range(9)] + [mp.mpf(0)]
    return [h[i] - h[i + 1] for i in range(9)]
def g(t): return CG * mp.exp(-BG * t / 2) * (mp.mpf(982) / 1000 / (1 + 164 * t / Y) + mp.mpf(18) / 1000 / (1 + t / (10 * Y)))
def phi(i, t):
    x = 2 * t / (t + mp.mpf(1) / 100) - 1
    return [mp.mpf(1), x, (3 * x * x - 1) / 2, (5 * x**3 - 3 * x) / 2][i]
def kc(wts, q, t):
    """capped one-probe density at (x, y) = (t + q, t)"""
    act = [(w, (a - q) / 2) for w, a in zip(wts, A) if q < a and w != 0]
    k = sum(w * (mp.mpf(1) if t < u else mp.mpf(1) / 2) for w, u in act)
    if t > RHO:
        for w, u in act:
            # int_rho^t (1/2)(1 + 1_{t - v < u}) dv / v
            lo = max(RHO, t - u)
            k -= w * (mp.log(t / RHO) / 2 + (mp.log(t / lo) / 2 if lo < t else 0))
    return k
def Z(wts, q, nu, i, j):
    z = 34 + 2j * mp.pi * nu
    tend = (SMAX - q) / 2
    br = {mp.mpf(0), tend, RHO}
    for a in A:
        if q < a:
            u = (a - q) / 2; br.add(u); br.add(u + RHO)
    br = sorted(b for b in br if 0 <= b <= tend)
    pts = []
    for a_, b_ in zip(br[:-1], br[1:]):
        n = max(1, int(mp.ceil((b_ - a_) / mp.mpf('0.0015'))))
        pts += [a_ + (b_ - a_) * m / n for m in range(n)]
    pts.append(br[-1])
    f = lambda t: kc(wts, q, t) * g(t + q) * phi(i, t + q) * g(t) * phi(j, t) * mp.exp(-z * (t + q / 2))
    return mp.quad(f, pts, maxdegree=4)
xs, ws = np.polynomial.legendre.leggauss(1)  # placeholder
def gl(n):
    return [(mp.legendre(n, 0), 0)]
def coeffs(wts, c, nu, i, j, nq=22):
    nodes, weights = mp.calculus.quadrature.GaussLegendre(mp.mp).calc_nodes(5, mp.mp.prec)[:0], None
    # Gauss-Legendre on [0,1] via numpy seed + Newton in mpmath
    x0, w0 = np.polynomial.legendre.leggauss(nq)
    out = [mp.mpc(0)] * 12
    for xr in x0:
        x = mp.findroot(lambda y: mp.legendre(nq, y), mp.mpf(float(xr)))
        dP = nq * (x * mp.legendre(nq, x) - mp.legendre(nq - 1, x)) / (x * x - 1)
        w = 2 / ((1 - x * x) * dP * dP)
        u = (x + 1) / 2
        val = Z(wts, (c + u) / 1000, nu, i, j)
        for l in range(12):
            out[l] += (w / 2) * mp.legendre(l, x) * val * (2 * l + 1) / 1000
    return out
vc = cum(Hc); flc = cum(Lc)
worst = 0.0
for (kern, wts, c, nu, i, j) in [(1, vc, 0, numax, 0, 0), (1, vc, 40, numax, 2, 1), (0, flc, 100, min(numax, 97), 3, 3), (1, vc, 76, 0, 1, 0)]:
    ref = coeffs(wts, c, nu, i, j)
    got = den[kern, nu, c, :, i, j]
    d = [abs(complex(r) - g_) for r, g_ in zip(ref, got)]
    worst = max(worst, max(d))
    print(f"kern {kern} cell {c} nu {nu} ij {i}{j}: |a_0| = {abs(got[0]):.3e}, max |diff| over l<12 = {max(d):.3e}, sum = {sum(d):.3e}")
print("worst coefficient difference:", worst)
