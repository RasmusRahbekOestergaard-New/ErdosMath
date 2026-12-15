"""Evaluator for the prime-side functional of the 158 manuscript (Glazer / GPT-6.3 Astra, commit 83f91d4)

    P(F,U) - |F|^2 ,   P(F,U) = 2<EF,EU> - |sqrt(q) EF|^2 - |EU/sqrt(p)|^2 ,

on the capped harmonic measure, for product-form trials
    H(x_1..x_k) = prod_i g(x_i) * sum_{a=0..3} H_a(s) * (1/k) sum_i phi_a(x_i),   s = x_1+...+x_k,
following the recipe of manuscript/chapters/unmarked.tex (Laplace inversion of the k-fold convolution density,
one distinguished site per mean, erasure of one site).  Independent double-precision implementation; the
manuscript's code is NOT run, its data file (chapters/data.tex) is read as data.

Usage:  glazer_pfu.py path/to/data.tex [k] [variant]
   k        number of sites (default 35, the manuscript's case)
   variant  'ms' (manuscript prices, default) | 'noyoung' (rows S74..S81 removed, shares as printed)
            | 'noyoung_reopt' (rows removed, crude per-prefix re-allocation of shares)

Labels: for k=35, variant ms, the printed intermediate values are reproduced (see data/glazer_pfu.txt); this is
a double-precision reproduction, not an interval-arithmetic proof.
"""
import sys, os, re
import numpy as np
from numpy.polynomial.legendre import leggauss

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_prices as GP

Y = 0.2866
NSH = 3477
h = Y / NSH
CAP = 0.14825
CG = 23.680632001327476
BG = 12.950966720631120
NU = 800
SIG = 34.0


def g(t):
    return CG * np.exp(-BG * t / 2) * (0.982 / (1 + 164 * t / Y) + 0.018 / (1 + 0.1 * t / Y))


def phis(t):
    x = 2 * t / (0.01 + t) - 1
    return np.array([np.ones_like(x), x, (3 * x * x - 1) / 2, (5 * x ** 3 - 3 * x) / 2])


def dcap(t):
    return np.where(t <= Y, 1 - np.log(np.maximum(1.0, t / CAP)), 0.0)


def read_profile(path, tag):
    rows = []
    for line in open(path):
        m = re.match(r"^%s(\d{3})\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s*$" % tag, line)
        if m:
            rows.append([int(x) for x in m.groups()])
    rows.sort()
    assert [r[0] for r in rows] == list(range(1, len(rows) + 1))
    a = np.array([r[1:] for r in rows], dtype=float) / 1e15
    return a[:, 0], a[:, 1:].T.copy()          # knots (m,), values (4, m)


class OneSite:
    """one-site transforms A_ab(z_nu) and primitives L_i, T_i of v_i = g d phi_i"""

    def __init__(self, step=0.00025, order=16):
        x, w = leggauss(order)
        edges = np.arange(0, int(round(0.28675 / step)) + 1) * step
        self.edges = edges
        a, b = edges[:-1], edges[1:]
        T = (a[:, None] + b[:, None]) / 2 + (b - a)[:, None] / 2 * x[None, :]
        W = (b - a)[:, None] / 2 * w[None, :]
        # transforms: integrate only up to Y (last piece shortened)
        bb = np.minimum(b, Y)
        Tz = (a[:, None] + bb[:, None]) / 2 + (bb - a)[:, None] / 2 * x[None, :]
        Wz = (bb - a)[:, None] / 2 * w[None, :]
        t = Tz.ravel(); wz = Wz.ravel()
        ph = phis(t)
        base = g(t) ** 2 * dcap(t) * wz
        z = SIG + 2j * np.pi * np.arange(NU + 1)
        Ez = np.exp(-z[:, None] * t[None, :])                 # (NU+1, nodes)
        self.A = np.empty((NU + 1, 4, 4), dtype=complex)
        for i in range(4):
            for j in range(i, 4):
                self.A[:, i, j] = self.A[:, j, i] = Ez @ (base * ph[i] * ph[j])
        self.A00_0 = float(np.sum(base))
        # primitives at the edges: L_i = int_0^x v_i, M_i = int_0^x t v_i   (full pieces, continued branch;
        # values are used only for x <= Y)
        tt = T.ravel()
        dd = 1 - np.log(np.maximum(1.0, tt / CAP))
        v = g(tt) * dd * phis(tt)                              # (4, nodes)
        n = len(a)
        self.Le = np.concatenate([np.zeros((4, 1)), np.cumsum((v * W.ravel()).reshape(4, n, -1).sum(2), axis=1)], axis=1)
        self.Me = np.concatenate([np.zeros((4, 1)), np.cumsum((v * tt * W.ravel()).reshape(4, n, -1).sum(2), axis=1)], axis=1)
        self.step = step
        self.gx, self.gw = leggauss(10)

    def LM(self, x):
        """L_i(x), M_i(x) for an array x (zero for x<=0); x <= Y assumed"""
        x = np.asarray(x, dtype=float)
        xp = np.clip(x, 0.0, Y)
        idx = np.minimum((xp / self.step).astype(int), len(self.edges) - 2)
        a = self.edges[idx]
        # make sure a <= xp
        fix = a > xp
        idx = idx - fix; a = self.edges[idx]
        half = (xp - a) / 2
        t = a[..., None] + half[..., None] * (1 + self.gx)
        d = 1 - np.log(np.maximum(1.0, t / CAP))
        # the piece containing xp lies on one side of the cap because the cap is an edge
        gv = g(t) * d
        ph = phis(t)                                            # (4, ..., q)
        wq = half[..., None] * self.gw
        L = self.Le[:, idx] + (ph * gv * wq).sum(-1)
        M = self.Me[:, idx] + (ph * gv * t * wq).sum(-1)
        pos = x > 0
        return L * pos, M * pos


def erased_columns(one, knots, vals, s, k, chunk=1500):
    return np.concatenate([_erased_columns(one, knots, vals, s[i:i + chunk], k) for i in range(0, len(s), chunk)], axis=1)


def _erased_columns(one, knots, vals, s, k):
    """H_{ai}(s) = int_0^Y H_a(s+t) v_i(t) dt (a,i in 0..3) and the erased column Htilde (4, len(s))"""
    m = len(knots)
    slopes = np.diff(vals, axis=1) / np.diff(knots)           # (4, m-1)
    Delta = np.zeros((4, m))                                   # change of slope, with the manuscript's sign
    # profile(y) = sum_j Delta_j (t_j - y)_+ + H(t_m) 1_{y<t_m} - H(t_1) 1_{y<t_1}
    # slope of (t_j - y)_+ is -1 for y < t_j; slope on (t_{j}, t_{j+1}) is -sum_{j'>j} Delta_j'
    sl = np.concatenate([np.zeros((4, 1)), slopes, np.zeros((4, 1))], axis=1)   # sl[:, j] = slope left of knot j
    Delta = sl[:, 1:] - sl[:, :-1]                             # slope right minus slope left at knot j
    # with ramps (t_j - y)_+ : slope left of knot j gets -Delta_j ... so coefficient is +(right-left)
    x = knots[None, :] - s[:, None]                            # (ns, m)
    L, M = one.LM(x)                                           # (4, ns, m)
    T = np.clip(x, 0, None)[None] * L - M
    Hai = np.einsum('am,ism->ais', Delta, T)
    Hai += vals[:, -1][:, None, None] * L[None, :, :, -1] - vals[:, 0][:, None, None] * L[None, :, :, 0]
    Ht = np.empty((4, len(s)))
    Ht[0] = Hai[0, 0] + (Hai[1, 1] + Hai[2, 2] + Hai[3, 3]) / k
    for a in (1, 2, 3):
        Ht[a] = (k - 1) / k * Hai[a, 0]
    return Ht


def interp_profile(knots, vals, s):
    out = np.empty((4, len(s)))
    for a in range(4):
        out[a] = np.interp(s, knots, vals[a], left=0.0, right=0.0)
    inside = (s >= knots[0]) & (s <= knots[-1])
    return out * inside


def rho_hat(one, K):
    A = one.A
    A00 = A[:, 0, 0]
    out = np.empty_like(A)
    for a in range(4):
        for b in range(4):
            out[:, a, b] = A00 ** (K - 2) * (A[:, a, b] * A00 + (K - 1) * A[:, a, 0] * A[:, 0, b]) / K
    return out


def density(rh, s):
    """D_K(s): (len(s), 4, 4)"""
    nu = np.arange(NU + 1)
    out = np.empty((len(s), 4, 4))
    wt = np.where(nu == 0, 1.0, 2.0)
    R = (rh * wt[:, None, None]).reshape(NU + 1, 16)
    for i0 in range(0, len(s), 4000):
        ss = s[i0:i0 + 4000]
        E = np.exp(2j * np.pi * ss[:, None] * nu[None, :])
        out[i0:i0 + 4000] = ((E @ R).real * np.exp(SIG * ss)[:, None]).reshape(-1, 4, 4)
    return out


def s_grid(knF, knU, order=14):
    cuts = set([0.0, Y])
    for r in range(1, NSH):
        cuts.add(r * h)
    for kn in (knF, knU):
        for t in kn:
            for c in (t, t - CAP):
                if 0 < c < Y:
                    cuts.add(float(c))
    cuts = np.array(sorted(cuts))
    keep = np.concatenate([[True], np.diff(cuts) > 1e-13])
    cuts = cuts[keep]
    x, w = leggauss(order)
    a, b = cuts[:-1], cuts[1:]
    S = ((a + b)[:, None] / 2 + (b - a)[:, None] / 2 * x).ravel()
    W = ((b - a)[:, None] / 2 * w).ravel()
    mid = np.repeat((a + b) / 2, order)
    shell = np.minimum(NSH, 1 + np.floor(mid / h).astype(int))
    return S, W, shell, len(a)


def prices(datatex, variant):
    recs, _ = GP.read_W(datatex)
    if variant == 'ms':
        ph, qh, _ = GP.run(recs)
    elif variant == 'noyoung':
        ph, qh, _ = GP.run(recs, drop_from=74)
    elif variant == 'noyoung_reopt':
        ph, qh, _ = GP.run(recs, drop_from=74, reopt=True)
    else:
        raise SystemExit("variant?")
    q = np.array([0.0] + [qh[r] / 1e13 for r in range(1, NSH + 1)])
    pd = np.zeros(NSH + 1)
    for r in range(1, 3190):
        pd[r] = 1e15 / ph[r] if ph[r] else np.inf
    return q, pd


class Evaluator:
    def __init__(self, datatex, k=35, order=14):
        self.k = k
        self.one = OneSite()
        self.knF, self.F = read_profile(datatex, 'F')
        self.knU, self.U = read_profile(datatex, 'U')
        self.S, self.W, self.shell, self.nint = s_grid(self.knF, self.knU, order)
        self.Dk = density(rho_hat(self.one, k), self.S)
        self.Dk1 = density(rho_hat(self.one, k - 1), self.S)

    def four(self, q, pd, F=None, U=None):
        F = self.F if F is None else F
        U = self.U if U is None else U
        k = self.k
        Fs = interp_profile(self.knF, F, self.S)
        Ft = erased_columns(self.one, self.knF, F, self.S, k)
        Ut = erased_columns(self.one, self.knU, U, self.S, k)
        mass = np.einsum('as,sab,bs,s->', Fs, self.Dk, Fs, self.W)
        fu = np.einsum('as,sab,bs->s', Ft, self.Dk1, Ut)
        ff = np.einsum('as,sab,bs->s', Ft, self.Dk1, Ft)
        uu = np.einsum('as,sab,bs->s', Ut, self.Dk1, Ut)
        mixed = 2 * k * np.sum(fu * self.W)
        qs = q[self.shell]; ps = pd[self.shell]
        cq = k * np.sum(qs * ff * self.W)
        with np.errstate(invalid='ignore'):
            t = np.where(uu != 0, ps * uu, 0.0)
        cp = k * np.sum(t * self.W)
        return mass, mixed, cq, cp


if __name__ == "__main__":
    datatex = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 35
    variant = sys.argv[3] if len(sys.argv) > 3 else 'ms'
    ev = Evaluator(datatex, k)
    print(f"k={k} variant={variant}; s-intervals {ev.nint}; A00(0) = {ev.one.A00_0:.14f}  (manuscript 1.00002630904538)")
    q, pd = prices(datatex, variant)
    print(f"int q = {h*q.sum():.16f} (ms .1720149714204241)   int 1/p = {h*pd[np.isfinite(pd)].sum():.16f} (ms .3241491752221598)")
    m, x, cq, cp = ev.four(q, pd)
    print(f"|F|^2           = {m:.15f}   (ms k=35: .999841951705476)")
    print(f"2<EF,EU>        = {x:.15f}   (ms k=35: 2.012994362800713)")
    print(f"|sqrt q EF|^2   = {cq:.15f}   (ms k=35: .004432511121075)")
    print(f"|EU/sqrt p|^2   = {cp:.15f}   (ms k=35: 1.017585934515339)")
    print(f"P(F,U)-|F|^2    = {x-cq-cp-m:.14f}   (ms k=35: -.00886603454118)")
