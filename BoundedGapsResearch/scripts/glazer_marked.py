"""Stage 2 of the multiplier-gain computation of the 158 manuscript: the contractions

    M(F,R), N(F,F), N(R,R)   and   Q = 2 M(F,R) - (26/25) N(F,F) - (14/13) N(R,R)

of its chapter "The gain from the ordinary multiplier" (polynomials (probes:orbits) in the one-site measures,
Laplace inversion in the mean total with z = 34 + 2 pi i nu, nu <= numax, convolution in the displacement on
cells of width 0.001 with Legendre orders <= 11, cyclic over 1024 cells).  Needs the single-site arrays written
by glazer_marked_site.py.  Independent double-precision implementation; the manuscript's code is not run.

Usage: glazer_marked.py data.tex sitedir [k=35] [numax=191]
"""
import sys, os
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_pfu as G
import glazer_marked_site as S1

NC = 1024
NL = 12
S0 = 0.065064868207467
NMESH = 400
DELTA = (G.Y - S0) / NMESH
NTC = 222            # test cells


def triangle_coeffs():
    """T_{lrs} = (2l+1) int_{x,y>=0, x+y<=1} p_l(x+y) p_r(x) p_s(y), p_l(u) = P_l(2u-1), split by parity of l+r+s"""
    xs, ws = leggauss(26)
    sg = (xs + 1) / 2; wsg = ws / 2
    tau = sg; wt = wsg
    Pl = legvander(2 * sg - 1, NL - 1)                         # (sigma, l)
    X = sg[:, None] * tau[None, :]                             # x = sigma tau
    Yv = sg[:, None] * (1 - tau[None, :])
    Pr = legvander(2 * X - 1, NL - 1)                          # (sigma, tau, r)
    Ps = legvander(2 * Yv - 1, NL - 1)
    T = np.einsum('a,a,b,al,abr,abs->lrs', wsg, sg, wt, Pl, Pr, Ps) * (2 * np.arange(NL) + 1)[:, None, None]
    l, r, s = np.meshgrid(np.arange(NL), np.arange(NL), np.arange(NL), indexing='ij')
    even = ((l + r + s) % 2 == 0)
    return T * even, T * (~even)


TE, TO = triangle_coeffs()
TEm = TE.reshape(NL, NL * NL).T.copy()        # (rs, l)
TOm = TO.reshape(NL, NL * NL).T.copy()
WROT = np.exp(-2j * np.pi * np.arange(NC) / NC)


def ang_terms(a, b):
    if a > 0 and b > 0:
        return [((a, b), (0, 0)), ((0, 0), (a, b)), ((a, 0), (0, b)), ((0, b), (a, 0))]
    if a > 0:
        return [((a, 0), (0, 0)), ((0, 0), (a, 0))]
    if b > 0:
        return [((0, b), (0, 0)), ((0, 0), (0, b))]
    return [((0, 0), (0, 0))]


def mprod(Sx, Tx):
    """product of two transformed cell measures with the angular sum rule.
    arrays (n, NC, 1+NL, 4, 4): slot 0 = atom, slots 1.. = Legendre orders"""
    out = np.zeros_like(Sx)
    n = Sx.shape[0]
    for a in range(4):
        for b in range(4):
            O = np.zeros((n, NC, NL, NL), dtype=complex)
            for (p, q) in ang_terms(a, b):
                s_ = Sx[..., p[0], p[1]]; t_ = Tx[..., q[0], q[1]]
                out[:, :, 0, a, b] += s_[:, :, 0] * t_[:, :, 0]
                out[:, :, 1:, a, b] += s_[:, :, :1] * t_[:, :, 1:] + s_[:, :, 1:] * t_[:, :, :1]
                O += s_[:, :, 1:, None] * t_[:, :, None, 1:]
            O = O.reshape(n * NC, NL * NL)
            ev = (O @ TEm).reshape(n, NC, NL); od = (O @ TOm).reshape(n, NC, NL)
            out[:, :, 1:, a, b] += ev * (1 + WROT)[None, :, None] + od * (1 - WROT)[None, :, None]
    return out


def full_cells(den, atom):
    """(n, 296, NL, 4, 4), (n, 296, 4, 4) on q >= 0  ->  transformed array (n, NC, 1+NL, 4, 4) on signed cells"""
    n = den.shape[0]
    Fm = np.zeros((n, NC, 1 + NL, 4, 4), dtype=complex)
    nc = den.shape[1]
    sign = (-1.0) ** np.arange(NL)
    Fm[:, :nc, 1:] = den
    Fm[:, NC - nc:, 1:] = (den.transpose(0, 1, 2, 4, 3) * sign[None, None, :, None, None])[:, ::-1]   # cell -c-1
    Fm[:, :nc, 0] += atom
    at = atom.transpose(0, 1, 3, 2)
    Fm[:, 0, 0] += at[:, 0]
    Fm[:, NC - nc + 1:, 0] += at[:, 1:][:, ::-1]                                                      # cell -c
    return np.fft.fft(Fm, axis=1)


class Tests:
    """moments (kernel:moments) of the tests H^{A,B}_{ij}(q; z) for A, B in {F, U}, as dual transformed arrays"""

    def __init__(self, datatex, nus, log=print):
        knF, F = G.read_profile(datatex, 'F'); knU, U = G.read_profile(datatex, 'U')
        nodes = S0 + DELTA * np.arange(NMESH + 1)
        V = np.zeros((NMESH, 2, 8))
        for a in range(4):
            fv = np.interp(nodes, knF, F[a])
            V[:, 0, a] = fv[:-1]; V[:, 1, a] = fv[1:]
            uv = np.interp(nodes, knU, U[a])
            last = int(round((knU[-1] - S0) / DELTA))
            V[:last, 0, 4 + a] = uv[:last]; V[:last, 1, 4 + a] = uv[1:last + 1]
        z = 34 + 2j * np.pi * nus
        nn = len(nus)
        D = np.zeros((nn, NMESH + 2, 2, 2, 8, 8), dtype=complex)
        ii = np.arange(NMESH)
        for k in range(NMESH):
            i = ii[:NMESH - k]
            E = np.exp(z[:, None] * (S0 + (i[None, :] + (k + 1) / 2) * DELTA))
            D[:, k] = DELTA * np.einsum('ni,iua,ivb->nuvab', E, V[k:], V[:NMESH - k], optimize=True)
        lam = z * DELTA
        gx, gw = leggauss(10); wj = (gx + 1) / 2; wwj = gw / 2

        def J(l):
            # J[n, point, u, v] = l int_0^1 exp(lam l (w-1/2)) L_u(1-l+lw) L_v(lw) dw
            lw = l[:, None] * wj[None, :]
            Lu = np.stack([l[:, None] - lw, 1 - l[:, None] + lw], axis=-1)        # L_0(1-l+lw) = l - lw
            Lv = np.stack([1 - lw, lw], axis=-1)
            ex = np.exp(lam[:, None, None] * (lw - l[:, None] / 2)[None])
            return np.einsum('npw,w,pwu,pwv->npuv', ex, wwj, Lu, Lv, optimize=True) * l[None, :, None, None]

        def Hq(q):
            x = q / DELTA
            k = np.minimum(np.floor(x + 1e-12).astype(int), NMESH)
            sg = np.clip(x - k, 0.0, 1.0)
            J1 = J(1 - sg); J2 = J(sg)
            return (np.einsum('npuvab,npuv->npab', D[:, k], J1, optimize=True)
                    + np.einsum('npuvab,npvu->npab', D[:, k + 1], J2, optimize=True))

        qx, qw = leggauss(14); uq = (qx + 1) / 2; wq = qw / 2
        mom = np.zeros((nn, NTC, 1 + NL, 8, 8), dtype=complex)
        for c in range(NTC):
            lo, hi = c * 1e-3, (c + 1) * 1e-3
            cuts = [lo] + [m * DELTA for m in range(int(lo / DELTA), int(hi / DELTA) + 2) if lo + 1e-13 < m * DELTA < hi - 1e-13] + [hi]
            qs = []; wsn = []
            for a_, b_ in zip(cuts[:-1], cuts[1:]):
                qs.append(a_ + (b_ - a_) * uq); wsn.append((b_ - a_) * wq)
            qs = np.concatenate(qs); wsn = np.concatenate(wsn)
            Hv = Hq(np.concatenate([[lo], qs]))
            mom[:, c, 0] = Hv[:, 0]
            u = np.clip((qs - lo) * 1e3, 0, 1)
            P = legvander(2 * u - 1, NL - 1) * (wsn * 1e3)[:, None]
            mom[:, c, 1:] = np.einsum('pl,npab->nlab', P, Hv[:, 1:], optimize=True)
        self.mom = mom
        FF = mom[..., :4, :4]; FU = mom[..., :4, 4:]; UF = mom[..., 4:, :4]; UU = mom[..., 4:, 4:]
        # the F,R test is symmetrised (the full pairing is symmetric), so that negative q is the transpose
        self.dual = {'FR': self._dual(FF - (FU + UF) / 2), 'FF': self._dual(FF), 'RR': self._dual(FF - FU - UF + UU)}
        self.Hq = Hq

    @staticmethod
    def _dual(m):
        n = m.shape[0]
        Tm = np.zeros((n, NC, 1 + NL, 4, 4), dtype=complex)
        sign = (-1.0) ** np.arange(NL)
        Tm[:, :NTC] = m
        mt = m.transpose(0, 1, 2, 4, 3)
        Tm[:, NC - NTC:, 1:] = (mt[:, :, 1:] * sign[None, None, :, None, None])[:, ::-1]
        Tm[:, NC - NTC + 1:, 0] = mt[:, 1:, 0][:, ::-1]
        return np.fft.ifft(Tm, axis=1)          # pairing = sum_j Mhat[j] * dual[j]


def background(one, K, nus, k):
    rh = G.rho_hat(one, K)[nus]
    mult = np.where(np.arange(4) > 0, float(K), 1.0)
    wt = np.where(nus == 0, 1.0, 2.0)
    return rh * mult[None, :, None] * mult[None, None, :] * wt[:, None, None]


def pair(Mx, bg, dual, k):
    """Re sum of comb(marked, background)/k^{#nonzero} against a dual test; Mx (n,NC,13,4,4) or None (identity)"""
    tot = 0.0
    div = np.where(np.arange(4) > 0, float(k), 1.0)
    for a in range(4):
        for b in range(4):
            if Mx is None:
                val = bg[:, a, b][:, None, None] * np.ones((1, NC, 1)) * np.eye(1, 1 + NL)[None]
                val = np.zeros(dual.shape[:3], dtype=complex); val[:, :, 0] = bg[:, a, b][:, None]
            else:
                val = 0
                for (p, q) in ang_terms(a, b):
                    val = val + Mx[..., p[0], p[1]] * bg[:, q[0], q[1]][:, None, None]
            tot += np.sum(val * dual[..., a, b]).real / (div[a] * div[b])
    return tot


def falling(k, j):
    out = 1
    for i in range(j):
        out *= (k - i)
    return out


def cstar(k, l0=S1.L_COEF[0], h0=S1.H_COEF[0], const=S1.CONST):
    return const + k * l0 + k * (k - 1) / 2 * h0 * h0


MONO = ['1', 'Bl', 'C1', 'D', 'El', 'Jl', 'Bl2', 'BlC1', 'C12', 'JlC1', 'DC1', 'D2', 'BlC12', 'C13', 'DC12', 'C14']
MARKS = [0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4]
TESTS = ('FR', 'FF', 'RR')


def contractions(datatex, sitedir, k=35, numax=191, chunk=16, log=print, tests=None, one=None):
    """pairings of the monomials MONO in the base one-site measures (with k - marks ordinary sites) with the tests"""
    den = np.load(os.path.join(sitedir, f"marked_den_{numax}.npy"), mmap_mode='r')
    atom = np.load(os.path.join(sitedir, f"marked_atom_{numax}.npy"), mmap_mode='r')
    nus_all = np.arange(numax + 1)
    one = one or G.OneSite()
    tests = tests or Tests(datatex, nus_all, log)
    parts = {nm: np.zeros(len(MONO)) for nm in TESTS}
    for i0 in range(0, numax + 1, chunk):
        nus = nus_all[i0:i0 + chunk]
        dn = np.asarray(den[:, i0:i0 + chunk]); at = np.asarray(atom[:, i0:i0 + chunk])
        Bl, C, Dm, El, Jl = (full_cells(dn[i], at[i]) for i in range(5))
        C2 = mprod(C, C)
        terms = [None, Bl, C, Dm, El, Jl, mprod(Bl, Bl), mprod(Bl, C), C2, mprod(Jl, C), mprod(Dm, C), mprod(Dm, Dm),
                 mprod(Bl, C2), mprod(C, C2), mprod(Dm, C2), mprod(C2, C2)]
        bgs = [background(one, k - m, nus, k) for m in range(5)]
        for nm in TESTS:
            du = tests.dual[nm][i0:i0 + chunk]
            for idx, Mx in enumerate(terms):
                parts[nm][idx] += pair(Mx, bgs[MARKS[idx]], du, k)
        log(f"contractions k={k}: nu {nus[0]}..{nus[-1]} done")
    return parts, tests, one


def assemble(parts, k, cs, alpha, beta, gamma):
    """M and N on one test for V = cs + sum_i (alpha Lcal_i + gamma Hcal_i) + beta^2 sum_{i<j} Hcal_i Hcal_j.
    The printed multiplier is alpha = beta = 1, gamma = (k-1) h0, cs = cstar(k)."""
    p = dict(zip(MONO, parts))
    k2, k3, k4 = falling(k, 2), falling(k, 3), falling(k, 4)
    pB = alpha * p['Bl'] + gamma * p['C1']
    pC2 = beta ** 2 * p['C12']
    pE = alpha ** 2 * p['El'] + 2 * alpha * gamma * p['Jl'] + gamma ** 2 * p['D']
    pB2 = alpha ** 2 * p['Bl2'] + 2 * alpha * gamma * p['BlC1'] + gamma ** 2 * p['C12']
    pJC = beta ** 2 * (alpha * p['JlC1'] + gamma * p['DC1'])
    pD2 = beta ** 4 * p['D2']
    pBDC = beta ** 2 * (alpha * p['BlC12'] + gamma * p['C13']) + beta ** 4 * p['DC12']
    pC4 = beta ** 4 * p['C14']
    Mv = cs * p['1'] + k * pB + k2 / 2 * pC2
    Nv = 2 * cs * Mv - cs * cs * p['1'] + k * pE + k2 * (pB2 + 2 * pJC + 0.5 * pD2) + k3 * pBDC + k4 / 4 * pC4
    return Mv, Nv


def Qvalue(parts, k, cs, alpha, beta, gamma):
    return (2 * assemble(parts['FR'], k, cs, alpha, beta, gamma)[0] - 26 / 25 * assemble(parts['FF'], k, cs, alpha, beta, gamma)[1]
            - 14 / 13 * assemble(parts['RR'], k, cs, alpha, beta, gamma)[1])


if __name__ == "__main__":
    from scipy.optimize import minimize
    datatex, sitedir = sys.argv[1], sys.argv[2]
    k = int(sys.argv[3]) if len(sys.argv) > 3 else 35
    numax = int(sys.argv[4]) if len(sys.argv) > 4 else 191
    parts, _, _ = contractions(datatex, sitedir, k, numax, log=lambda *a: None)
    np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', f'glazer_marked_parts_k{k}_nu{numax}.npy'),
            np.array([parts[nm] for nm in TESTS]))
    x0 = (cstar(k), 1.0, 1.0, (k - 1) * S1.H_COEF[0])
    MFR = assemble(parts['FR'], k, *x0)[0]; NFF = assemble(parts['FF'], k, *x0)[1]; NRR = assemble(parts['RR'], k, *x0)[1]
    print(f"k={k} numax={numax}  printed multiplier: c*={x0[0]:.12f}")
    print(f"M(F,R) = {MFR:.14f}   (ms k=35: .00995429787405)")
    print(f"N(F,F) = {NFF:.14f}   (ms k=35: .00732249973749)")
    print(f"N(R,R) = {NRR:.14f}   (ms k=35: .00237086570029)")
    print(f"Q finite = 2M - 26/25 N(F,F) - 14/13 N(R,R) = {Qvalue(parts, k, *x0):.12f}   (ms k=35: .009739956036)")
    r = minimize(lambda x: -Qvalue(parts, k, *x), x0, method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-14, maxiter=20000))
    print(f"re-scaled multiplier (c*, alpha, beta, gamma free; same bands): Q = {-r.fun:.12f} at c*={r.x[0]:.6f} alpha={r.x[1]:.5f} "
          f"beta={r.x[2]:.5f} gamma={r.x[3]:.6f} (printed gamma {(k-1)*S1.H_COEF[0]:.6f})")
    for nm in TESTS:
        print(f"  monomial pairings [{nm}]: " + " ".join(f"{m}={x:.6e}" for m, x in zip(MONO, parts[nm])))
