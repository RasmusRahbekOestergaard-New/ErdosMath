"""The loss from the common mask in the 158 manuscript, recomputed from its recipe (chapters "The mass removed by
the common mask" and "Integrating the erased coordinate over the bad set"), for k sites:

   m, n, j   (upper bounds for int_B F^2, U^2, R^2: slab sums FI, UI, JI, FO plus the small-cut term)
   S_F, S_U  (upper bounds, large cuts in four blocks of seven, plus the small-cut term)
   D_q, D_p, D_1 (operator bounds of the prices chapter)
   loss = 2 sqrt(k Y m S_F) + 2 sqrt(k X' n S_U) + (13 + D_q) m + D_p n + (26 + D_1) j

These are the manuscript's UPPER BOUNDS (coverings, step majorants, hull enclosures), evaluated in double
precision without its error allowances; they are not the exact masked integrals.  Independent implementation;
the manuscript's code is not run.   Usage: glazer_mask.py data.tex [k=35] [variant=ms] [restrict]
"""
import sys, os
from math import ceil, floor, log
from fractions import Fraction as Fr
import numpy as np
from numpy.polynomial.legendre import leggauss

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_pfu as G

Y = G.Y; NSH = G.NSH; h = G.h
XP = 3189 * h
DL = 0.0005
NLAB = 574
NCY = 1024
PST = 0.64
OM = 2 * np.pi / PST
FMAX = 570
A_ = 0.1798; O_ = 0.200; P0 = 0.525858; X_ = 0.262920; X0_ = 0.262938   # d_I uses X-.010 = .252920, d_O uses .272938


def d_in(v):
    return max(Fr(1798, 10000), min(Fr(252920, 10 ** 6) - Fr(3, 2) * v, Fr(325858, 10 ** 6) - 3 * v))


def d_out(v):
    return max(Fr(2, 10), min(Fr(272938, 10 ** 6) - Fr(3, 2) * v, Fr(346058, 10 ** 6) - 3 * v))


def windows():
    """first-crossing windows (slabs:window) for the inner and outer thresholds, as index arrays, cuts 0..27"""
    out = {}
    for nm, d in (('I', d_in), ('O', d_out)):
        t = [floor(d(Fr(7, 1000) + Fr(15, 10000) * i) / Fr(5, 10000)) for i in range(29)]
        w = [np.arange(t[1] + 1, 1024)]
        for i in range(1, 28):
            w.append(np.arange(t[i + 1] + 1, t[i] + 1))
        out[nm] = w
    return out


def site_recurrences(i_cut):
    b = 14 + 3 * i_cut; c = 297
    D = np.ones(NLAB)
    for i in range(b, NLAB):
        D[i] = min(1.0, D[i - b:i].sum() / i)
    M = np.zeros(NLAB + 1); M[0] = 1.0
    for j in range(b + 1, NLAB + 1):
        M[j] = M[max(0, j - c):j - b + 1].sum() / (j - 1)
    return D, M


def mu_matrix(D, M):
    """mu[i, j] = 1_{j <= i+1} M_j D_{max(0,i-j)} on cell i (0..573), label j (0..574)"""
    i = np.arange(NLAB)[:, None]; j = np.arange(NLAB + 1)[None, :]
    return np.where(j <= i + 1, M[None, :] * D[np.maximum(0, i - j)], 0.0)


PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]


class SiteCells:
    """cell integrals of exp(-z_f x) g^2 phi_a phi_b on [i delta, (i+1) delta), i < 574, f <= FMAX"""

    def __init__(self):
        gx, gw = leggauss(10)
        half = DL / 2
        edges = np.arange(2 * NLAB) * half
        x = (edges[:, None] + half * (gx + 1) / 2).ravel(); w = np.tile(half * gw / 2, 2 * NLAB)
        ph = G.phis(x); g2 = G.g(x) ** 2 * w
        f = np.arange(FMAX + 1)
        E = np.exp(-(18 + 1j * OM * f)[:, None] * x[None, :])                # (f, nodes)
        self.cell = np.empty((FMAX + 1, NLAB, len(PAIRS)), dtype=complex)
        for n, (a, b) in enumerate(PAIRS):
            self.cell[:, :, n] = (E * (g2 * ph[a] * ph[b])[None, :]).reshape(FMAX + 1, NLAB, -1).sum(2)

    def transforms(self, mu):
        """A[f, pair, label] padded to NCY and transformed over the label: values at the 1024th roots of unity"""
        A = np.einsum('fin,ij->fnj', self.cell, mu, optimize=True)           # (f, pair, 575)
        return np.fft.fft(A, n=NCY, axis=2)

    def joint(self, At, K):
        """C_ab for K sites: A00^{K-2}/K (A00 A_ab + (K-1) A_a0 A_0b), as label coefficient arrays (f, pair, NCY)"""
        idx = {p: n for n, p in enumerate(PAIRS)}
        A00 = At[:, 0]
        C = np.empty_like(At)
        for n, (a, b) in enumerate(PAIRS):
            C[:, n] = A00 ** (K - 2) / K * (A00 * At[:, n] + (K - 1) * At[:, idx[(0, a)]] * At[:, idx[(0, b)]])
        return C            # still in the transformed domain


def profile_products(kn, vals, lo, hi):
    """B_ab(f) = (2 - 1_{a=b}) int_lo^hi exp(z_f s) T_a T_b ds, a <= b; profile (kn, vals) piecewise linear, zero outside"""
    cuts = sorted(set([lo, hi] + [float(t) for t in kn if lo < t < hi]))
    gx, gw = leggauss(16)
    a_, b_ = np.array(cuts[:-1]), np.array(cuts[1:])
    s = ((a_ + b_)[:, None] / 2 + (b_ - a_)[:, None] / 2 * gx).ravel(); w = ((b_ - a_)[:, None] / 2 * gw).ravel()
    T = G.interp_profile(kn, vals, s)
    f = np.arange(FMAX + 1)
    E = np.exp((18 + 1j * OM * f)[:, None] * s[None, :]) * w[None, :]
    return np.stack([(2 - (a == b)) * (E @ (T[a] * T[b])) for (a, b) in PAIRS], axis=1)      # (f, pair)


def tiny_slabs(k):
    """(slabs:tinycost) with k sites, plain floating point"""
    x = (np.arange(286600) + 0.0) * 1e-6
    g2 = G.g(x) ** 2
    I0 = g2.sum() * 1e-6
    tot = 0.0
    for j in range(1, 281):
        lj = 0.007 / 1.03 ** min(j, 18)
        Jj = (g2 * np.maximum(np.exp(-15 * x / lj), 1 / 15)).sum() * 1e-6
        tot += Jj ** (k - 1)
    return k * 46 ** 2 * np.exp(15 * 1.545) * I0 * tot


def tiny_virtual(k, KH):
    x = np.linspace(0, Y, 400001); dx = x[1] - x[0]
    g2 = G.g(x[:-1]) ** 2
    I = g2.sum() * dx
    tot = 0.0
    for r in range(331):
        l = 0.007 * (40 / 41) ** r
        tot += ((g2 * np.maximum(np.exp(-14 * x[:-1] / l), 1 / 14)).sum() * dx) ** (k - 2)
    return k * (log(k) / (k - 1)) * KH ** 2 * k * np.exp(21.525) * I * tot


def slabs(datatex, k=35, sc=None, log_=print, F=None, U=None):
    knF, F0 = G.read_profile(datatex, 'F'); knU, U0 = G.read_profile(datatex, 'U')
    F = F0 if F is None else F; U = U0 if U is None else U
    sc = sc or SiteCells()
    xplus = ceil(XP * 1e15) / 1e15
    # R = F - U on the union of knots
    knR = np.array(sorted(set(knF) | set(knU)))
    Rv = G.interp_profile(knF, F, knR) - G.interp_profile(knU, U, knR)
    # U jumps to zero at its last knot: R is evaluated piecewise, so integrate R^2 via separate products
    BF_in = profile_products(knF, F, 0.2133, xplus)
    BU_in = profile_products(knU, U, 0.2133, min(xplus, knU[-1]))
    BF_out = profile_products(knF, F, xplus, Y)
    # R^2 inner: split at U's last knot so that the jump is respected
    BR_in = profile_products(knR, Rv, 0.2133, float(knU[-1])) + profile_products(knF, F, float(knU[-1]), xplus)
    win = windows()
    tot = dict(FI=0.0, UI=0.0, JI=0.0, FO=0.0)
    eta = np.where(np.arange(FMAX + 1) == 0, 1.0, 2.0)
    for i in range(28):
        D, M = site_recurrences(i)
        At = sc.transforms(mu_matrix(D, M))
        C = np.fft.ifft(sc.joint(At, k), axis=2)                            # label coefficients (f, pair, NCY)
        sI = C[:, :, win['I'][i]].sum(2); sO = C[:, :, win['O'][i]].sum(2)
        for nm, B, sw in (('FI', BF_in, sI), ('UI', BU_in, sI), ('JI', BR_in, sI), ('FO', BF_out, sO)):
            tot[nm] += float(np.sum(eta * np.sum(B * sw, axis=1).real) / PST)
    tiny = tiny_slabs(k)
    res = dict(tot, tiny=tiny, m=tot['FI'] + tot['FO'] + tiny, n=tot['UI'] + tiny, j=tot['JI'] + tot['FO'] + tiny)
    return res, sc


# ---- ball arithmetic for the enclosures W_ta of the virtual chapter ----
class Ball:
    def __init__(s, c, r=0.0):
        s.c = np.asarray(c, dtype=float); s.r = np.zeros_like(s.c) + r

    def __add__(s, o):
        o = o if isinstance(o, Ball) else Ball(np.zeros_like(s.c) + o)
        return Ball(s.c + o.c, s.r + o.r)
    __radd__ = __add__

    def __sub__(s, o):
        o = o if isinstance(o, Ball) else Ball(np.zeros_like(s.c) + o)
        return Ball(s.c - o.c, s.r + o.r)

    def __mul__(s, o):
        o = o if isinstance(o, Ball) else Ball(np.zeros_like(s.c) + o)
        return Ball(s.c * o.c, (np.abs(s.c) + s.r) * o.r + np.abs(o.c) * s.r)
    __rmul__ = __mul__

    def inv(s):
        return Ball(1 / s.c, np.abs(1 / s.c) * s.r / (np.abs(s.c) - s.r))

    def exp(s):
        return Ball(np.exp(s.c), np.exp(s.c) * np.expm1(s.r))


def W_balls():
    """W[t, a] = int_{I_t} g d phi_a as balls (24 sub-balls of radius h/48 per shell)"""
    t = np.arange(NSH)[:, None]; kk = np.arange(24)[None, :]
    y = Ball(h * (48 * t + 2 * kk + 1) / 48, h / 48)
    yY = y * (1 / Y)
    gb = ((yY * (-G.BG * Y / 2)).exp() * ((yY * 164 + 1).inv() * 0.982 + (yY * 0.1 + 1).inv() * 0.018)) * G.CG
    num = y - G.CAP
    lo = num.c - num.r; hi = num.c + num.r
    cpos = np.where(hi <= 0, 0.0, np.where(num.c < 0, 0.0, num.c)); rpos = np.where(hi <= 0, 0.0, num.r)
    r = Ball(cpos, rpos) * (y + G.CAP).inv()
    r2 = r * r
    acc = Ball(np.zeros_like(y.c) + 1 / 39)
    for q in range(18, -1, -1):
        acc = acc * r2 + 1 / (2 * q + 1)
    d = (acc * r) * (-2.0) + 1.0
    ap = (y * 2) * (y + 0.01).inv() - 1.0
    ap2 = ap * ap
    ph = [Ball(np.ones_like(y.c)), ap, (ap2 * 3 - 1.0) * 0.5, (ap * (ap2 * 5 - 3.0)) * 0.5]
    gd = gb * d
    Wc = np.empty((NSH, 4)); Wr = np.empty((NSH, 4))
    for a in range(4):
        v = gd * ph[a]
        Wc[:, a] = v.c.sum(1) * h / 24; Wr[:, a] = v.r.sum(1) * h / 24
    return Wc, Wr


def hulls(kn, vals):
    """midpoint and half-width of the range of each profile on [n h, (n+2) h], n = 0..NSH-1 (zero outside the knots)"""
    c = np.zeros((4, NSH)); r = np.zeros((4, NSH))
    for n in range(NSH):
        lo, hi = n * h, (n + 2) * h
        if hi < kn[0] or lo > kn[-1]:
            continue
        l2, h2 = max(lo, kn[0]), min(hi, kn[-1])
        i0 = np.searchsorted(kn, l2, side='right'); i1 = np.searchsorted(kn, h2, side='left')
        for a in range(4):
            cand = [np.interp(l2, kn, vals[a]), np.interp(h2, kn, vals[a])] + list(vals[a][i0:i1])
            if lo < kn[0] or hi > kn[-1]:
                cand.append(0.0)
            mn, mx = min(cand), max(cand)
            c[a, n] = (mn + mx) / 2; r[a, n] = (mx - mn) / 2
    return c, r


def corr(Yv, Xv):
    """out[m] = sum_{t>=0, m+t<NSH} X[t] Y[m+t]"""
    return np.correlate(Yv, Xv, 'full')[NSH - 1:]


def erased_balls(kn, vals, Wc, Wr, k):
    c, r = hulls(kn, vals)
    Wabs = np.abs(Wc) + Wr
    bc = np.empty((4, NSH)); br = np.empty((4, NSH))
    bc[0] = corr(c[0], Wc[:, 0]) + sum(corr(c[a], Wc[:, a]) for a in (1, 2, 3)) / k
    br[0] = (corr(r[0], Wabs[:, 0]) + corr(np.abs(c[0]), Wr[:, 0])
             + sum(corr(np.abs(c[a]), Wr[:, a]) + corr(r[a], Wabs[:, 0]) for a in (1, 2, 3)) / k)
    for a in (1, 2, 3):
        bc[a] = (k - 1) / k * corr(c[a], Wc[:, 0])
        br[a] = (k - 1) / k * (corr(r[a], Wabs[:, 0]) + corr(np.abs(c[a]), Wr[:, 0]))
    return bc, br


def step_table(k):
    """the step majorant (virtual:step) of (1/(k-1)) log(k t/(t+k-1)), in thousandths, cumulative right-endpoint values"""
    rs = [1, 1.5, 2, 3, 4, 5]
    cum = [ceil(1000 * (t - 1) / (t + k - 1) - 1e-9) for t in rs[1:]] + [ceil(1000 * log(k) / (k - 1))]
    u = [cum[0]] + [cum[i] - cum[i - 1] for i in range(1, 6)]
    return rs, u


def virtual(datatex, k=35, variant='ms', sc=None, log_=print, F=None, U=None):
    knF, F0 = G.read_profile(datatex, 'F'); knU, U0 = G.read_profile(datatex, 'U')
    F = F0 if F is None else F; U = U0 if U is None else U
    sc = sc or SiteCells()
    q, pd = G.prices(datatex, variant)
    Wc, Wr = W_balls()
    bFc, bFr = erased_balls(knF, F, Wc, Wr, k)
    bUc, bUr = erased_balls(knU, U, Wc, Wr, k)
    qs = q[1:]; ps = pd[1:]                                    # shell m uses prices of index m+1
    alF = bUc - qs[None, :] * bFc; eF = (bUr + qs[None, :] * bFr).sum(0)
    psf = np.where(np.isfinite(ps), ps, 0.0)
    alU = (bFc - psf[None, :] * bUc)[:, :3189]; eU = (bFr + psf[None, :] * bUr).sum(0)[:3189]
    sup = (float((np.abs(alF).sum(0) + eF).max()), float((np.abs(alU).sum(0) + eU).max()))

    def gamma(al, e):
        Gm = np.empty((al.shape[1], len(PAIRS)))
        for n, (a, b) in enumerate(PAIRS):
            Gm[:, n] = 1.5 * al[a] * al[b] * (1 if a == b else 2)
        Gm[:, 0] += 3 * e * e
        return Gm

    f = np.arange(FMAX + 1); z = 18 + 1j * OM * f
    J0 = np.expm1(z * h) / z

    def prefix(Gm):
        m = np.arange(Gm.shape[0])
        Jm = J0[:, None] * np.exp(z[:, None] * (m * h)[None, :])            # (f, m)
        P = np.zeros((FMAX + 1, NSH + 1, len(PAIRS)), dtype=complex)
        P[:, 1:Gm.shape[0] + 1] = np.cumsum(Jm[:, :, None] * Gm[None], axis=1)
        P[:, Gm.shape[0] + 1:] = P[:, Gm.shape[0]][:, None]
        return P

    PF = prefix(gamma(alF, eF)); PU = prefix(gamma(alU, eU))
    rs, ur = step_table(k)
    xj = [Fr(5, 10000) * max(0, j - 1) for j in range(NLAB + 1)]
    hq = Fr(2866, 10000) / 3477; Yq = Fr(2866, 10000); Xq = 3189 * hq

    def Tarr(P, T, L):
        out = np.zeros((FMAX + 1, NLAB + 1, len(PAIRS)), dtype=complex)
        for r_, u_ in zip(rs, ur):
            N = np.array([max(0, ceil(min(T - x, L - Fr(r_) * x) / hq)) for x in xj])
            out += u_ / 1000 * P[:, N]
        return out

    cols = {('F', 'I'): Tarr(PF, Xq, Yq), ('F', 'O'): Tarr(PF, Yq, Yq), ('U', 'I'): Tarr(PU, Xq, Xq)}
    win = windows()
    eta = np.where(f == 0, 1.0, 2.0)
    blocks = {c_: np.zeros(4) for c_ in cols}
    for l in range(28):
        D, M = site_recurrences(l)
        Ct = sc.joint(sc.transforms(mu_matrix(D, M)), k - 1)               # transformed (f, pair, NCY)
        for c_, Tm in cols.items():
            MT = (Tm * M[None, :, None]).transpose(0, 2, 1)                 # (f, pair, label)
            conv = np.fft.ifft(np.fft.fft(MT, n=NCY, axis=2) * Ct, axis=2)  # cyclic convolution in the label
            val = conv[:, :, win[c_[1]][l]].sum(2).sum(1).real
            blocks[c_][l // 7] += float(k * np.sum(eta * val) / PST)
    tinyF = tiny_virtual(k, max(4.2, sup[0])); tinyU = tiny_virtual(k, max(2.1, sup[1]))
    SF = blocks[('F', 'I')].sum() + blocks[('F', 'O')].sum() + tinyF
    SU = blocks[('U', 'I')].sum() + tinyU
    return dict(sup=sup, blocks=blocks, tinyF=tinyF, tinyU=tinyU, SF=SF, SU=SU), sc


def operator_bounds(datatex, k=35, variant='ms', restrict=False):
    """restrict=True takes the maximum in D_p only over the shells that meet the support of the printed U
    (EC vanishes at retained totals beyond the last knot of U); the manuscript uses all shells <= 3189."""
    q, pd = G.prices(datatex, variant)
    zr = (np.arange(1, NSH + 1) - 1) * h
    D1 = k * Y * log(k) / (k - 1)
    Dq = float(np.max(k * (Y - zr) * q[1:]))
    rmax = 3189
    if restrict:
        knU, _ = G.read_profile(datatex, 'U')
        rmax = min(3189, 1 + int(knU[-1] / h))
    Dp = float(np.max(log(2) * (k * XP - (k - 2) * np.maximum(0.2133, zr[:rmax])) + k * (XP - zr[:rmax]) * (pd[1:rmax + 1] - 1)))
    return D1, Dq, Dp


def loss(datatex, k=35, variant='ms', log_=print, F=None, U=None, restrict=False):
    sl, sc = slabs(datatex, k, F=F, U=U)
    vi, _ = virtual(datatex, k, variant, sc, F=F, U=U)
    D1, Dq, Dp = operator_bounds(datatex, k, variant, restrict)
    m, n, j = sl['m'], sl['n'], sl['j']
    t1 = 2 * np.sqrt(k * Y * m * vi['SF']); t2 = 2 * np.sqrt(k * XP * n * vi['SU'])
    tot = t1 + t2 + (13 + Dq) * m + Dp * n + (26 + D1) * j
    return dict(slabs=sl, virtual=vi, D1=D1, Dq=Dq, Dp=Dp, terms=(t1, t2, (13 + Dq) * m, Dp * n, (26 + D1) * j), loss=tot)


if __name__ == "__main__":
    datatex = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 35
    variant = sys.argv[3] if len(sys.argv) > 3 else 'ms'
    restrict = len(sys.argv) > 4 and sys.argv[4] == 'restrict'
    r = loss(datatex, k, variant, restrict=restrict)
    sl, vi = r['slabs'], r['virtual']
    print(f"k={k} variant={variant} D_p restricted to the support of U: {restrict}   (all in millionths; manuscript k=35 values in brackets)")
    print(f"slab sums: FI={1e6*sl['FI']:.7f} [5.5852844]  UI={1e6*sl['UI']:.6f} [10.861970]  JI={1e6*sl['JI']:.7f} [2.5201472]  "
          f"FO={1e6*sl['FO']:.7f} [5.1547696]  small cuts={1e6*sl['tiny']:.4f} [<.028]")
    print(f"m={1e6*sl['m']:.4f} [<10.77]  n={1e6*sl['n']:.4f} [<10.891]  j={1e6*sl['j']:.4f} [<7.704]")
    print(f"sup of |A|/G: F {vi['sup'][0]:.8f} [4.17836410]   U {vi['sup'][1]:.8f} [2.02203633]")
    for c_, ref in ((('F', 'I'), "[.020426 .047553 .830923 6.891612]"), (('F', 'O'), "[.022595 .197297 2.140083 11.229363]"),
                    (('U', 'I'), "[.000485 .004921 .067747 .332943]")):
        print(f"blocks {c_}: " + " ".join(f"{1e6*x:.6f}" for x in vi['blocks'][c_]) + "  " + ref)
    print(f"small cuts: S_F part {1e6*vi['tinyF']:.4f} [<.020]  S_U part {1e6*vi['tinyU']:.4f} [<.005];  "
          f"S_F={1e6*vi['SF']:.4f} [<21.5: 21.381+.020]  S_U={1e6*vi['SU']:.4f} [<.432: .4061+.005]")
    print(f"D_1={r['D1']:.6f} [1.05]  D_q={r['Dq']:.9f} [1.215277778]  D_p={r['Dp']:.9f} [1.499895016]")
    print("loss terms: " + " ".join(f"{1e6*x:.3f}" for x in r['terms']) + "  [96.390 13.159 153.106 16.337 208.393]")
    print(f"total mask loss = {1e6*r['loss']:.3f} millionths  [487.386]")
