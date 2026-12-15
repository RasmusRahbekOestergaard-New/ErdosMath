"""Error allowance of the multiplier line (Proposition `marked:bound` of the 158 manuscript) restated for k sites.

This is NOT a certificate of Q.  It recomputes, in ball arithmetic / exact rationals, the three error terms that the
manuscript adds to its finite contraction (.000101 arithmetic + .0000163 frequency tail + .0000011 inversion
= .000130 at 35 sites), with the orbit counts, c_*, the per-site coefficients and the backgrounds rho^_{k-m} of k sites.

Certified here (Arb, given the manuscript's formulas):
  * the background tables W_m, T'_m of (marked:freq) for K = k - m, m = 0..4;
  * the Wiener factors J_17(F), J_17(R), J_0(F), J_0(R) (step rule of the manuscript; exact knot data);
  * the weighted coefficient sums behind the mass bounds (kernel:mass) at k sites (the coefficient of H inside the
    linear part is (k-1) h_0, so they depend on k) and the resulting frequency-tail and inversion costs.
Taken from the manuscript and not re-derived (they do not depend on k):
  * the local table (marked:localtable) for the five single-site arrays at 35 sites.  The arrays for k sites are
    B + (k-35) h_0 C_1,  J + (k-35) h_0 D,  E + 2 (k-35) h_0 J + ((k-35) h_0)^2 D; their bounds follow from the
    manuscript's addition rule;
  * the propagation recurrence (marked:prod) and the roundoff constants in (marked:total).  These describe the
    manuscript's own 53-bit procedure; the double-precision evaluation in glazer_marked.py is a different program.

Usage: cert_marked_allow.py data.tex [k=36]
"""
import sys, os
from fractions import Fraction as Fr
from math import comb, factorial
from flint import arb, acb, fmpq, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_pfu as C

A_MILLI = [18, 33, 47, 62, 77, 93, 110, 135, 148]
L_COEF = [-6519, 1199, 5083, 7039, 6487, 5601, 4808, 3552, 2939, 1042]
H_COEF = [28939, -22178, -33413, -13695, -7615, -2040, -57, 0, 0, 0]
CONST = Fr(-9998, 10 ** 6)
E = lambda s: Fr(s)

# (marked:localtable): atom (1e-5), density rows 0..11 (first two columns 10^(-l-2), last three 10^(-l-3)), e (1e-12)
TAB = {
    'atom': ['0', '0', '3.204', '3.159', '3.142'],
    0: ['2.170', '2.579', '1.849', '1.114', '1.351'], 1: ['2.031', '2.301', '1.837', '1.176', '1.389'],
    2: ['2.448', '2.744', '2.292', '1.493', '1.749'], 3: ['2.627', '2.891', '2.595', '1.734', '2.009'],
    4: ['2.644', '2.872', '2.723', '1.853', '2.130'], 5: ['2.454', '2.649', '2.584', '1.775', '2.032'],
    6: ['2.324', '2.502', '2.466', '1.698', '1.942'], 7: ['2.340', '2.517', '2.487', '1.714', '1.960'],
    8: ['2.441', '2.625', '2.595', '1.788', '2.045'], 9: ['2.587', '2.782', '2.751', '1.896', '2.168'],
    10: ['2.768', '2.976', '2.943', '2.028', '2.319'], 11: ['2.981', '3.206', '3.170', '2.185', '2.498'],
    'e': ['8.737', '10.330', '.9453', '.6509', '.7464'],
}
NAMES = ['B', 'C1', 'D', 'E', 'J']


def local_table():
    out = {}
    for c, nm in enumerate(NAMES):
        a = [Fr(TAB['atom'][c]) / 10 ** 5]
        for l in range(12):
            a.append(Fr(TAB[l][c]) / 10 ** (l + 2 + (1 if c >= 2 else 0)))
        out[nm] = (a, Fr(TAB['e'][c]) / 10 ** 12)
    return out


def S(a):
    return sum(a)


def legendre_shifted(n):
    return [Fr((-1) ** (n - i) * comb(n, i) * comb(n + i, i)) for i in range(n + 1)]


def triangle_tau():
    """tau_lrs = (|round(1e18 T_lrs)| + 1) 1e-18 for nonzero T_lrs, 0 <= r,s <= 11, 0 <= l <= 23"""
    P = [legendre_shifted(n) for n in range(24)]
    mom = [[sum(P[l][m] / (m + n + 1) for m in range(l + 1)) for n in range(26)] for l in range(24)]
    tau = {}
    for r in range(12):
        for s in range(12):
            conv = [Fr(0)] * 26
            for i in range(r + 1):
                for j in range(s + 1):
                    conv[i + j + 1] += P[r][i] * P[s][j] * Fr(factorial(i) * factorial(j), factorial(i + j + 1))
            for l in range(24):
                T = (2 * l + 1) * sum(conv[n] * mom[l][n] for n in range(1, r + s + 2))
                if T != 0:
                    assert abs(T) <= 1
                    t = round(T * 10 ** 18)
                    assert t != 0
                    tau[(l, r, s)] = Fr(abs(t) + 1, 10 ** 18)
    return tau


def prod(x, y, tau):
    (a, e), (b, f) = x, y
    u = [a[0] * b[0]] + [a[0] * b[l + 1] + a[l + 1] * b[0] for l in range(12)]
    L = Fr(0)
    for (l, r, s), t in tau.items():
        v = 2 * t * a[r + 1] * b[s + 1]
        if r + s <= 14 and l <= 11:
            u[l + 1] += v
        else:
            L += v
    err = e * (S(b) + f) + f * S(a) + L + Fr(1, 10 ** 13) * S(u) + Fr(1, 10 ** 16) * S(a) * S(b)
    return ([(1 + Fr(1, 10 ** 12)) * w for w in u], err)


def add(x, y, cy=Fr(1)):
    (a, e), (b, f) = x, y
    u = [p + abs(cy) * q for p, q in zip(a, b)]
    return ([(1 + Fr(1, 10 ** 12)) * w for w in u], e + abs(cy) * f + Fr(1, 10 ** 15) * S(u))


def up(x, digits=6):
    """float upper bound of a Fraction or arb, for printing and further exact use"""
    if isinstance(x, Fr):
        return float(x) * (1 + 1e-12)
    return float(x.abs_upper())


def frac_up(x):
    """rational upper bound of an arb"""
    f = float(x.abs_upper())
    return Fr(f) * (1 + Fr(1, 10 ** 12))


def J_factors(datatex):
    """upper bounds of J_sigma(A) = sum_i |e^{sigma s} A_i(s)|_2 for A = F, R and sigma = 17, 0 (step rule)"""
    knF, F = C.read_profile(datatex, 'F'); knU, U = C.read_profile(datatex, 'U')
    cuts = sorted(set(knF) | set(knU))

    def val(kn, vals, a, x, side):
        # piecewise linear with zero extension; side = +1: limit from the right, -1: from the left
        if x < kn[0] or x > kn[-1] or (x == kn[0] and side < 0) or (x == kn[-1] and side > 0):
            return fmpq(0)
        import bisect
        j = bisect.bisect_right(kn, x) - 1
        if side < 0 and kn[j] == x:
            j -= 1
        j = min(j, len(kn) - 2)
        return vals[a][j] + (vals[a][j + 1] - vals[a][j]) * (x - kn[j]) / (kn[j + 1] - kn[j])

    out = {}
    for sig in (17, 0):
        for nm in ('F', 'R'):
            tot = arb(0)
            for a in range(4):
                acc = arb(0)
                for lo, hi in zip(cuts[:-1], cuts[1:]):
                    ends = []
                    for x, side in ((lo, 1), (hi, -1)):
                        v = val(knF, F, a, x, side)
                        if nm == 'R':
                            v = v - val(knU, U, a, x, side)
                        ends.append(v * v)
                    acc += C.A(hi - lo) * (2 * sig * C.A(hi)).exp() * C.A(max(ends))
                tot += acc.sqrt()
            out[(nm, sig)] = tot
    return out


def main():
    datatex = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    log = lambda *a: print(*a, flush=True)
    h0 = Fr(H_COEF[0], 10 ** 6); l0 = Fr(L_COEF[0], 10 ** 6)
    cs = CONST + k * l0 + Fr(k * (k - 1), 2) * h0 * h0
    k2, k3, k4 = k * (k - 1), k * (k - 1) * (k - 2), k * (k - 1) * (k - 2) * (k - 3)
    log(f"k = {k}: c_* = {float(cs):.12f}; orbit counts k, k2/2, k2, 2 k2, k2/2, k3, k4/4 = "
        f"{k}, {k2 // 2}, {k2}, {2 * k2}, {k2 // 2}, {k3}, {k4 // 4}")

    # ---- per-site coefficients and the weighted sums behind (kernel:mass)
    a = [Fr(0)] + [Fr(x, 1000) for x in A_MILLI]
    da = [a[i + 1] - a[i] for i in range(9)]
    lam = [Fr(L_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    eta = [Fr(H_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    fl = [lam[i] - lam[i + 1] for i in range(9)]; v = [eta[i] - eta[i + 1] for i in range(9)]
    f = [fl[i] + (k - 1) * h0 * v[i] for i in range(9)]
    sf = sum(abs(x) for x in f); sv = sum(abs(x) for x in v)
    wf = sum(a[i + 1] * abs(f[i]) for i in range(9)); wv = sum(a[i + 1] * abs(v[i]) for i in range(9))
    log(f"sum |f_j| = {float(sf):.6f}, sum |v_j| = {float(sv):.6f} (manuscript at 35 sites: both < 3.23)")
    log(f"sum a_j |f_j| = {float(wf):.6f}, sum a_j |v_j| = {float(wv):.6f} (manuscript at 35 sites: < .136, < .115)")
    fac = Fr(17, 10) * Fr(125, 100)
    b, c = fac * wf, fac * wv
    d, e, j = fac * Fr(35, 8) * wv * wv, fac * Fr(35, 8) * wf * wf, fac * Fr(35, 8) * wf * wv
    log("mass bounds (B, C1, D, E, J) at k sites, by the rule of (kernel:mass): "
        + ", ".join(f"{float(x):.5f}" for x in (b, c, d, e, j)) + "   (manuscript at 35 sites: .30, .25, .125, .175, .15)")
    acs = abs(cs)
    mvec = [acs, k * b, Fr(k2, 2) * c * c, Fr(0), Fr(0)]
    nvec = [acs * acs, 2 * acs * mvec[1] + k * e, 2 * acs * mvec[2] + k2 * (b * b + 2 * j * c + d * d / 2),
            k3 * (b + d) * c * c, Fr(k4, 4) * c ** 4]

    # ---- Wiener factors
    Jf = J_factors(datatex)
    for key in (('F', 17), ('R', 17), ('F', 0), ('R', 0)):
        log(f"J_{key[1]}({key[0]}) < {up(Jf[key]):.4f}")
    log("   (manuscript: 384.94, 305.65, 8.55, 3.52; used as 390, 320, 10, 5)")
    JF, JR, JF0, JR0 = (frac_up(Jf[x]) for x in (('F', 17), ('R', 17), ('F', 0), ('R', 0)))
    Aw = 2 * JF * JR; Bw = Fr(14, 13) * JR ** 2 + Fr(26, 25) * JF ** 2
    Aw0 = 2 * JF0 * JR0; Bw0 = Fr(14, 13) * JR0 ** 2 + Fr(26, 25) * JF0 ** 2

    # ---- backgrounds
    Aab, A00_0, _ = C.one_site(lambda *x: None)
    W = []; T = []; U = []; inv = []
    for m in range(5):
        K = k - m
        rh = C.rho_hat(Aab, K)
        w = arb(0); t = arb(0); u = arb(0); w1 = arb(0); t1 = arb(0)
        for nu in range(C.NU + 1):
            mult = 1 if nu == 0 else 2
            big = max((mult * rh[nu][x][y]).abs_upper() for x in range(4) for y in range(4))
            rad = max(mult * (rh[nu][x][y].real.rad() + rh[nu][x][y].imag.rad()) + mult * rh[nu][x][y].abs_upper() * arb(10) ** -15
                      for x in range(4) for y in range(4))
            big1 = max(mult * (abs(rh[nu][x][y].real) + abs(rh[nu][x][y].imag)).abs_upper() for x in range(4) for y in range(4))
            if nu < 192:
                w += big; u += rad; w1 += big1
            else:
                t += big; t1 += big1
        W.append(frac_up(w)); T.append(frac_up(t)); U.append(frac_up(u))
        inv.append(frac_up(C.inversion_error(K, A00_0)))
        log(f"m = {m} (K = {K}): W_m < {float(W[-1]):.5f}   T'_m < {float(T[-1]):.4e}   radii+conversion U'_m < {float(U[-1]):.3e}"
            f"   inversion error per entry < {float(inv[-1]):.3e}"
            f"   [with |Re|+|Im| as modulus, as in the manuscript: W {float(w1.abs_upper()):.5f}, T' {float(t1.abs_upper()):.4e}]")
    log("   (manuscript at 35 sites: W = .06856 .08197 .09834 .1173 .1391; 1e15 T' = .4290 1.216 4.197 12.26 37.82;"
        " 1e13 U' = 1.258 1.354 1.564 1.812 2.100; inversion 3e-12)")
    tail = sum((Aw * mvec[i] + Bw * nvec[i]) * T[i] for i in range(5))
    invc = sum((Aw0 * mvec[i] + Bw0 * nvec[i]) * inv[i] for i in range(5))
    log(f"frequency tail 192 <= nu <= 800: cost < {float(tail) * 1.000001:.3e}   (manuscript at 35 sites: < .0000163)")
    log(f"inversion error: cost < {float(invc) * 1.000001:.3e}   (manuscript at 35 sites: < .0000011)")

    # ---- arithmetic allowance (marked:total), manuscript's recurrence with its local table
    tab = local_table(); tau = triangle_tau()
    g = (k - 35) * h0
    Bk = tab['B'] if g == 0 else add(tab['B'], tab['C1'], g)
    Jk = tab['J'] if g == 0 else add(tab['J'], tab['D'], g)
    Ek = tab['E'] if g == 0 else add(add(tab['E'], tab['J'], 2 * g), tab['D'], g * g)
    C1, D = tab['C1'], tab['D']
    CC = prod(C1, C1, tau); BB = prod(Bk, Bk, tau); JC = prod(Jk, C1, tau); DD = prod(D, D, tau)
    BDCC = prod(add(Bk, D), CC, tau); C4 = prod(CC, CC, tau)
    one = ([Fr(1)] + [Fr(0)] * 12, Fr(0))
    Uu = U                                  # our enclosures in place of the manuscript's U'_m
    termsM = [(acs, 0, one), (Fr(k), 1, Bk), (Fr(k2, 2), 2, CC)]
    termsN = [(2 * acs * vv, m, x) for vv, m, x in termsM] + [(acs * acs, 0, one), (Fr(k), 1, Ek), (Fr(k2), 2, BB),
              (Fr(2 * k2), 2, JC), (Fr(k2, 2), 2, DD), (Fr(k3), 3, BDCC), (Fr(k4, 4), 4, C4)]
    res = {}
    for nm, terms in (('M', termsM), ('N', termsN)):
        Ssum = sum(vv * S(x[0]) * (W[m] + Uu[m]) for vv, m, x in terms)
        X1 = sum(vv * x[1] * W[m] for vv, m, x in terms)
        X2 = sum(vv * S(x[0]) * Uu[m] for vv, m, x in terms)
        tot = X1 + X2 + (Fr(1, 10 ** 13) + 445 * 5 * Fr(1, 10 ** 14) + 2 * Fr(1, 10 ** 12)) * Ssum
        res[nm] = tot
        log(f"polynomial {nm}: S < {float(Ssum):.4f}  X1 < {float(X1):.3e}  X2 < {float(X2):.3e}  bound (marked:total) < {float(tot):.3e}")
    log("   (manuscript at 35 sites: M: .170, 5.95e-11, 2.79e-13, 6.40e-11;  N: .538, 2.99e-10, 8.44e-13, 3.13e-10)")
    arith = Aw * res['M'] + Bw * res['N']
    log(f"arithmetic and discretisation allowance of the manuscript's procedure: < {float(arith) * 1.000001:.3e}   (manuscript: < .000101)")
    total = arith + tail + invc
    log(f"TOTAL ALLOWANCE at k = {k}: < {float(total) * 1.000001:.3e}   (manuscript at 35 sites: < .000130)")
    log("Status: tail and inversion costs are certified given (kernel:mass) and (kernel:wiener); the arithmetic allowance is the "
        "manuscript's recurrence with its printed local table and applies to the manuscript's 53-bit procedure, not to glazer_marked.py.")


if __name__ == "__main__":
    ctx.prec = 110
    main()
