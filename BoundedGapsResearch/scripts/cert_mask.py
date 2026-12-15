"""Rigorous enclosure (Arb ball arithmetic via python-flint) of the mask-loss chain of the 158 manuscript for k
sites and a given exact price table: Propositions `slabs:bounds` and `virtual:bounds`, the operator constants of
`prices:operators`, and the loss bound of the conclusion,

    loss <= 2 sqrt(k Y m S_F) + 2 sqrt(k X' n S_U) + (13 + D_q) m + D_p n + (26 + D_1) j .

Every quantity is an Arb ball; truncations are bounded as in the manuscript:
  - cell integrals of exp(-z_f x) g^2 phi_a phi_b: 16-point Gauss on half cells, analytic error from a complex box
  - frequencies: f <= FM kept or bounded individually by 2 L0^2 m_f^(K-2) / P; f > FM by the integral test with V0
  - cyclic label algebra modulo 1024: exact evaluation at the roots of unity (ball DFT)
  - small cuts: upper Riemann sums of decreasing integrands
Usage: cert_mask.py data.tex [k=36] [variant=noyoung_reopt] [nproc=4]
"""
import sys, os, json
from fractions import Fraction as Fr
from math import ceil, floor
from multiprocessing import Pool
from flint import arb, acb, acb_mat, arb_mat, arb_poly, fmpq, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_prices as GP
import glazer_mask as GM
import cert_pfu as C
from cert_pfu import A, up, gfun, phifun, box, gauss, Q, Yq, hq, NSH, CAPq, PAIRS

ctx.prec = 110
DLq = Q(1, 2000); NLAB = 574; NCY = 1024
PSTq = Q(64, 100)
FM = 510
RD = Q(1, 1000)
XPq = hq * 3189
OMIT = arb('1e-24')
GL = {}


def U(x):
    """exact upper endpoint of a real ball as an arb"""
    return x.mid() + x.rad()


def cplx_pm(e):
    return acb(arb(0, 1) * e, arb(0, 1) * e)


def cell_integrals(log):
    """CI[pair] = acb_mat (FM+1) x 574 of int_cell exp(-z_f x) g^2 phi_a phi_b dx, with quadrature error in the radii"""
    xs, ws = gauss(16)
    eta = A(Q(1, 8))
    two_pi = 2 * arb.pi()
    om = two_pi / A(PSTq)
    data = [[None] * NLAB for _ in range(10)]
    half = DLq / 4
    for i in range(NLAB):
        tot = None
        err = [arb(0)] * 10
        for hcell in range(2):
            lo = DLq * i + DLq / 2 * hcell
            mid = lo + half
            B = box(mid, RD)
            gb = gfun(B); pb = phifun(B)
            eb = ((A(RD) - A(mid)) * 18 + om * FM * A(RD)).exp()
            sup = up(gb * gb) * eb
            for n_, (a, b) in enumerate(PAIRS):
                err[n_] = err[n_] + 2 * A(2 * half) * sup * up(pb[a]) * up(pb[b]) * eta ** 32 / (1 - eta)
            E = []; V = []
            for x, w in zip(xs, ws):
                t = A(mid) + A(half) * x
                g2 = gfun(t); g2 = g2 * g2 * w * A(half)
                ph = phifun(t)
                V.append([acb(g2 * ph[a] * ph[b]) for (a, b) in PAIRS])
                e0 = (t * (-18)).exp()
                E.append([acb(-2 * f * t / A(PSTq)).exp_pi_i() * e0 for f in range(FM + 1)])
            M1 = acb_mat(FM + 1, 16, [E[j][f] for f in range(FM + 1) for j in range(16)])
            M2 = acb_mat(16, 10, [V[j][n_] for j in range(16) for n_ in range(10)])
            tot = M1 * M2 if tot is None else tot + M1 * M2
        for n_ in range(10):
            data[n_][i] = [tot[f, n_] + cplx_pm(err[n_]) for f in range(FM + 1)]
        if i % 100 == 0:
            log(f"cell integrals {i}/{NLAB}")
    return [acb_mat(FM + 1, NLAB, [data[n_][i][f] for f in range(FM + 1) for i in range(NLAB)]) for n_ in range(10)]


def site_recurrences(i_cut):
    b = 14 + 3 * i_cut; c = 297
    D = [arb(1)] * NLAB
    for i in range(b, NLAB):
        s = arb(0)
        for a in range(i - b, i):
            s += D[a]
        v = s / i
        D[i] = v if v < 1 else (arb(1) if v > 1 else v.union(arb(1)))
        if D[i].rad() > 0:
            D[i] = U(D[i])                      # an upper bound is all that is needed
        assert D[i] <= D[i - 1]                # monotone majorant (needed for the variation bound V0)
    M = [arb(0)] * (NLAB + 1); M[0] = arb(1)
    for j in range(b + 1, NLAB + 1):
        s = arb(0)
        for a in range(max(0, j - c), j - b + 1):
            s += M[a]
        M[j] = U(s / (j - 1))
    return D, M


def profile_products(kn, vals, lo, hi):
    """B[pair] = list over f of (2 - 1_{a=b}) int_lo^hi exp(z_f s) T_a T_b ds; T piecewise linear on fmpq knots"""
    xs, ws = gauss(16)
    cuts = sorted(set([lo, hi] + [t for t in kn if lo < t < hi]))
    om = 2 * arb.pi() / A(PSTq)
    out = [[acb(0)] * (FM + 1) for _ in range(10)]
    rr = Q(5, 1000)
    for a_, b_ in zip(cuts[:-1], cuts[1:]):
        if b_ <= kn[0] or a_ >= kn[-1]:
            continue
        j = max(jj for jj in range(len(kn) - 1) if kn[jj] <= a_)
        assert b_ <= kn[j + 1]
        mid = (a_ + b_) / 2; half = (b_ - a_) / 2
        sl = [(vals[a][j + 1] - vals[a][j]) / (kn[j + 1] - kn[j]) for a in range(4)]
        Tsup = [A(max(abs(vals[a][j]), abs(vals[a][j + 1]))) + A(abs(sl[a])) * A(rr + half) for a in range(4)]
        eta = A(half) / A(rr)
        eb = (18 * (A(mid) + A(rr)) + om * FM * A(rr)).exp()
        E = []; V = []
        for x, w in zip(xs, ws):
            s = A(mid) + A(half) * x
            T = [A(vals[a][j]) + A(sl[a]) * (s - A(kn[j])) for a in range(4)]
            V.append([acb((2 - (a == b)) * T[a] * T[b] * w * A(half)) for (a, b) in PAIRS])
            e0 = (s * 18).exp()
            E.append([acb(2 * f * s / A(PSTq)).exp_pi_i() * e0 for f in range(FM + 1)])
        M1 = acb_mat(FM + 1, 16, [E[i][f] for f in range(FM + 1) for i in range(16)])
        M2 = acb_mat(16, 10, [V[i][n_] for i in range(16) for n_ in range(10)])
        R = M1 * M2
        for n_, (a, b) in enumerate(PAIRS):
            err = 2 * A(b_ - a_) * 2 * Tsup[a] * Tsup[b] * eb * eta ** 32 / (1 - eta)
            for f in range(FM + 1):
                out[n_][f] = out[n_][f] + R[f, n_] + cplx_pm(err)
    return out


def window_weights(idx):
    """w[l] = (1/1024) sum_{n in idx} exp(+2 pi i l n / 1024), idx a contiguous range"""
    a, b = int(idx[0]), int(idx[-1])
    out = []
    for l in range(NCY):
        if l == 0:
            out.append(acb(b - a + 1) / NCY)
        else:
            num = acb(Q(2 * l * a, NCY)).exp_pi_i() - acb(Q(2 * l * (b + 1), NCY)).exp_pi_i()
            den = 1 - acb(Q(2 * l, NCY)).exp_pi_i()
            out.append(num / den / NCY)
    return out


def dft(v):
    """values sum_j v_j exp(-2 pi i j l / 1024), l = 0..1023"""
    return acb.dft(list(v) + [acb(0)] * (NCY - len(v)))


def Tcolumns(f):
    """T_ab(j, z_f) for the three columns; cached per process"""
    if f in GL['Tcache']:
        return GL['Tcache'][f]
    z = acb(18, 2 * arb.pi() * f / A(PSTq))
    zh = z * A(hq)
    J0 = (zh.exp() - 1) / z
    step = zh.exp()
    res = {}
    for H in ('F', 'U'):
        Gm = GL['Gamma'][H]
        pref = [[acb(0)] * 10]
        Jm = J0
        cur = [acb(0)] * 10
        for m in range(len(Gm)):
            g = Gm[m]
            cur = [cur[n_] + g[n_] * Jm for n_ in range(10)]
            pref.append(cur)
            Jm = acb(18 * A(hq) * (m + 1), 2 * arb.pi() * f / A(PSTq) * A(hq) * (m + 1)).exp() * J0
        res[H] = pref
    out = {}
    for col, (H, Nj) in GL['Ncols'].items():
        pref = res[H]
        last = len(pref) - 1
        Tj = []
        for j in range(NLAB + 1):
            acc = [acb(0)] * 10
            for u_, N in zip(GL['ur'], Nj[j]):
                p = pref[min(N, last)]
                acc = [acc[n_] + p[n_] * u_ for n_ in range(10)]
            Tj.append([x / 1000 for x in acc])
        out[col] = Tj
    GL['Tcache'][f] = out
    return out


def do_cut(i_cut):
    k = GL['k']
    D, M = site_recurrences(i_cut)
    MU = acb_mat(NLAB, NLAB + 1, [(M[j] * D[max(0, i - j)] if j <= i + 1 else arb(0)) for i in range(NLAB) for j in range(NLAB + 1)])
    Aall = [ci * MU for ci in GL['CI']]                       # each (FM+1) x 575
    A00 = Aall[0]
    L0 = arb(0)
    for j in range(NLAB + 1):
        L0 += A00[0, j].real
    L0 = U(L0)
    # variation bound V0 = 2 sum_j M_j G_j^2
    V0 = arb(0)
    for j in range(NLAB + 1):
        x = A(DLq * max(0, j - 1))
        Gj = A(C.CGq) * (A(Q(982, 1000)) / (1 + 164 * x / A(Yq)) + A(Q(18, 1000)))
        V0 += 2 * M[j] * Gj * Gj
    V0 = U(V0)
    om = 2 * arb.pi() / A(PSTq)
    P = A(PSTq)
    Msum = arb(0)
    for j in range(NLAB + 1):
        Msum += M[j]
    idx = {p: n for n, p in enumerate(PAIRS)}
    wI = GL['wts'][('I', i_cut)]; wO = GL['wts'][('O', i_cut)]
    slab = {nm: arb(0) for nm in ('FI', 'UI', 'JI', 'FO')}
    virt = {c: arb(0) for c in GL['Ncols']}
    errS = {nm: arb(0) for nm in slab}; errV = {c: arb(0) for c in virt}
    nkept = 0
    for f in range(FM + 1):
        mf = arb(0)
        for j in range(NLAB + 1):
            mf += abs(A00[f, j]).abs_upper()
        mf = U(mf)
        bS = 2 * L0 * L0 * mf ** (k - 2) / P
        bV = 2 * L0 * L0 * mf ** (k - 3) / P
        if f > 0 and bV < OMIT and bS < OMIT:
            for nm in slab:
                errS[nm] += GL['Kval'][nm] * bS
            for c in virt:
                errV[c] += GL['Dstar_noM'][c] * Msum * bV
            continue
        nkept += 1
        eta_f = 1 if f == 0 else 2
        hat = [dft([Aall[n_][f, j] for j in range(NLAB + 1)]) for n_ in range(10)]
        Tc = Tcolumns(f)
        MT = {c: [dft([Tc[c][j][n_] * M[j] for j in range(NLAB + 1)]) for n_ in range(10)] for c in virt}
        sI = [acb(0)] * 10; sO = [acb(0)] * 10
        vv = {c: acb(0) for c in virt}
        for l in range(NCY):
            a00 = hat[0][l]
            p2 = a00 ** (k - 3)
            for n_, (a, b) in enumerate(PAIRS):
                core = a00 * hat[n_][l]; cross = hat[idx[(0, a)]][l] * hat[idx[(0, b)]][l]
                Ck = p2 * a00 * (core + (k - 1) * cross) / k
                Ck1 = p2 * (core + (k - 2) * cross) / (k - 1)
                sI[n_] += Ck * wI[l]; sO[n_] += Ck * wO[l]
                tI = Ck1 * wI[l]; tO = Ck1 * wO[l]
                for c in virt:
                    vv[c] += MT[c][n_][l] * (tI if c[1] == 'I' else tO)
        for nm, sw in (('FI', sI), ('UI', sI), ('JI', sI), ('FO', sO)):
            B = GL['B'][nm]
            t = acb(0)
            for n_ in range(10):
                t += B[n_][f] * sw[n_]
            slab[nm] += eta_f * t.real / P
        for c in virt:
            virt[c] += k * eta_f * vv[c].real / P
    # frequencies above FM (integral test)
    tailS = 2 * L0 * L0 / P * (V0 / (om * FM)) ** (k - 2) * FM / (k - 3)
    tailV = 2 * L0 * L0 / P * (V0 / (om * FM)) ** (k - 3) * FM / (k - 4)
    out = {}
    for nm in slab:
        out[nm] = U(slab[nm] + errS[nm] + GL['Kval'][nm] * tailS)
    for c in virt:
        out[c[0] + c[1] + 'v'] = U(virt[c] + errV[c] + GL['Dstar_noM'][c] * Msum * tailV)
    assert all(v.is_finite() for v in out.values()), 'non-finite ball in a cut'  # mid_rad_10exp maps these to 0
    return i_cut, nkept, {key: v.mid_rad_10exp() for key, v in out.items()}, (float(L0), float(V0))


def W_balls():
    """W[t][a]: balls for int_{I_t} g d phi_a dy from 24 sub-balls of radius h/48"""
    out = []
    capA = A(CAPq)
    for t in range(NSH):
        acc = [arb(0)] * 4
        for kk in range(24):
            c = hq * (48 * t + 2 * kk + 1) / 48
            y = A(c) + arb(0, 1) * A(hq / 48)
            lo = c - hq / 48; hi = c + hq / 48
            if hi <= CAPq:
                d = arb(1)
            elif lo >= CAPq:
                d = 1 - (y / capA).log()
            else:
                d = arb(1).union(1 - (A(hi) / capA).log())
            gd = gfun(y) * d
            ph = phifun(y)
            acc = [acc[a] + gd * (ph[a] if a else 1) for a in range(4)]
        out.append([x * A(hq / 24) for x in acc])
    return out


def hulls(kn, vals):
    """exact midpoint and half-width of the range of each profile on [n h, (n+2) h]"""
    c = [[Q(0)] * NSH for _ in range(4)]; r = [[Q(0)] * NSH for _ in range(4)]
    m = len(kn)
    j0 = 0
    for n in range(NSH):
        lo, hi = hq * n, hq * (n + 2)
        if hi < kn[0] or lo > kn[-1]:
            continue
        l2, h2 = max(lo, kn[0]), min(hi, kn[-1])
        while j0 < m - 2 and kn[j0 + 1] <= l2:
            j0 += 1

        def val(a, x):
            j = j0
            while j < m - 2 and kn[j + 1] < x:
                j += 1
            return vals[a][j] + (vals[a][j + 1] - vals[a][j]) * (x - kn[j]) / (kn[j + 1] - kn[j])
        inner = [j for j in range(j0, min(m, j0 + 6)) if l2 < kn[j] < h2]
        for a in range(4):
            cand = [val(a, l2), val(a, h2)] + [vals[a][j] for j in inner]
            if lo < kn[0] or hi > kn[-1]:
                cand.append(Q(0))
            mn, mx = min(cand), max(cand)
            c[a][n] = (mn + mx) / 2; r[a][n] = (mx - mn) / 2
    return c, r


def corr(Wlist, Clist):
    """out[m] = sum_{t >= 0, m + t < NSH} W[t] C[m + t] via a polynomial product"""
    p = arb_poly(list(reversed(Wlist))) * arb_poly(Clist)
    co = p.coeffs()
    co = co + [arb(0)] * (2 * NSH - len(co))
    return co[NSH - 1:2 * NSH - 1]


def erased_balls(kn, vals, W, k):
    c, r = hulls(kn, vals)
    cA = [[A(x) for x in row] for row in c]; rA = [[A(x) for x in row] for row in r]
    W0 = [w[0] for w in W]
    W0abs = [w[0].abs_upper() for w in W]
    b = [None] * 4
    b0 = corr(W0, [arb(0, 1) * rA[0][n] + cA[0][n] for n in range(NSH)])
    for a in (1, 2, 3):
        t1 = corr([w[a] for w in W], cA[a])
        t2 = corr(W0abs, rA[a])
        b0 = [x + (y + arb(0, 1) * z) / k for x, y, z in zip(b0, t1, t2)]
        ba = corr(W0, [arb(0, 1) * rA[a][n] + cA[a][n] for n in range(NSH)])
        b[a] = [x * (k - 1) / k for x in ba]
    b[0] = b0
    return b


def riemann_upper(fun, hi, n):
    """upper bound of int_0^hi of a decreasing nonnegative function by n left rectangles"""
    s = arb(0); step = A(hi) / n
    for i in range(n):
        s += fun(step * i)
    return U(s * step)


def main():
    datatex = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    variant = sys.argv[3] if len(sys.argv) > 3 else 'noyoung_reopt'
    nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    log = lambda *a: print(*a, flush=True)
    recs, _ = GP.read_W(datatex)
    kw = {'ms': {}, 'noyoung_reopt': dict(drop_from=74, reopt=True)}[variant]
    phat, qhat, _ = GP.run(recs, **kw)
    qv = [Q(qhat[r], 10 ** 13) for r in range(1, NSH + 1)]                  # shell m (0-based) -> q
    pdv = [Q(10 ** 15, phat[r]) for r in range(1, 3190)]
    knF, F = C.read_profile(datatex, 'F'); knU, Up = C.read_profile(datatex, 'U')
    GL['k'] = k
    # ---- operator constants
    D1 = U(k * A(Yq) * arb(k).log() / (k - 1))
    Dq = max(k * (Yq - hq * r) * qv[r] for r in range(NSH))
    log2 = U(arb(2).log())
    Dp = arb(0)
    for r in range(3189):
        z = hq * r
        v = log2 * A(k * XPq - (k - 2) * max(Q(2133, 10000), z)) + A(k * (XPq - z) * (pdv[r] - 1))
        if not (v <= Dp):
            Dp = U(v)
    log(f"k={k} variant={variant}: D_1 <= {float(D1):.9f}, D_q = {float(Dq.p)/float(Dq.q):.9f}, D_p <= {float(Dp):.9f}")
    # ---- slab inputs
    xplus = Q(ceil(Fr(int(XPq.p), int(XPq.q)) * 10 ** 15), 10 ** 15)
    knR = sorted(set(knF) | set(knU))

    def at(kn, vals, a, x):
        if x < kn[0] or x > kn[-1]:
            return Q(0)
        j = max(jj for jj in range(len(kn) - 1) if kn[jj] <= x)
        return vals[a][j] + (vals[a][j + 1] - vals[a][j]) * (x - kn[j]) / (kn[j + 1] - kn[j])
    knR1 = [t for t in knR if t <= knU[-1]]
    R = [[at(knF, F, a, t) - at(knU, Up, a, t) for t in knR1] for a in range(4)]
    lowq = Q(2133, 10000)
    BFI = profile_products(knF, F, lowq, xplus)
    BUI = profile_products(knU, Up, lowq, min(xplus, knU[-1]))
    BFO = profile_products(knF, F, xplus, Yq)
    BR1 = profile_products(knR1, R, lowq, knU[-1]); BR2 = profile_products(knF, F, knU[-1], xplus)
    BJI = [[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(BR1, BR2)]
    GL['B'] = dict(FI=BFI, UI=BUI, JI=BJI, FO=BFO)
    diag = [n for n, (a, b) in enumerate(PAIRS) if a == b]
    GL['Kval'] = {nm: U(4 * sum((B[n][0].real for n in diag), arb(0))) for nm, B in GL['B'].items()}
    log("K constants:", {nm: float(v) for nm, v in GL['Kval'].items()})
    # ---- virtual inputs
    W = W_balls()
    bF = erased_balls(knF, F, W, k); bU = erased_balls(knU, Up, W, k)
    Gamma = {'F': [], 'U': []}
    sup = {'F': arb(0), 'U': arb(0)}
    for H, rng in (('F', NSH), ('U', 3189)):
        for m in range(rng):
            if H == 'F':
                balls = [bU[a][m] - A(qv[m]) * bF[a][m] for a in range(4)]
            else:
                balls = [bF[a][m] - A(pdv[m]) * bU[a][m] for a in range(4)]
            al = [x.mid() for x in balls]
            e = arb(0)
            for x in balls:
                e += x.rad()
            sv = U(sum((abs(x) for x in al), arb(0)) + e)
            if not (sv <= sup[H]):
                sup[H] = sv
            g = []
            for (a, b) in PAIRS:
                g.append(A(Q(3, 2)) * al[a] * al[b] * (1 if a == b else 2))
            g[0] = g[0] + 3 * e * e
            Gamma[H].append(g)
    log(f"sup of |A_H|/G: F <= {float(sup['F']):.8f}, U <= {float(sup['U']):.8f}")
    GL['Gamma'] = Gamma
    # step majorant
    rs = [Fr(1), Fr(3, 2), Fr(2), Fr(3), Fr(4), Fr(5)]
    cum = [ceil(1000 * (t - 1) / (t + k - 1)) for t in rs[1:]]
    top = U(1000 * arb(k).log() / (k - 1))
    cum.append(int(ceil(float(top) + 1e-9)))
    assert arb(cum[-1]) >= top
    ur = [cum[0]] + [cum[i] - cum[i - 1] for i in range(1, 6)]
    GL['ur'] = ur
    clog = Q(sum(ur), 1000)
    log("step majorant u_r:", ur)
    hF = Fr(2866, 10000) / 3477; YF = Fr(2866, 10000); XF = 3189 * hF
    xj = [Fr(1, 2000) * max(0, j - 1) for j in range(NLAB + 1)]
    cols = {('F', 'I'): ('F', XF, YF), ('F', 'O'): ('F', YF, YF), ('U', 'I'): ('U', XF, XF)}
    GL['Ncols'] = {}
    GL['Dstar_noM'] = {}
    for c, (H, T, L) in cols.items():
        GL['Ncols'][c] = (H, [[max(0, ceil(min(T - x, L - r_ * x) / hF)) for r_ in rs] for x in xj])
        tot = arb(0)
        J18 = ((18 * A(hq)).exp() - 1) / 18
        for m in range(min(len(Gamma[H]), int(T / hF))):
            Jm = (18 * A(hq) * m).exp() * J18
            for g in Gamma[H][m]:
                tot += abs(g) * Jm
        GL['Dstar_noM'][c] = U(k * A(clog) * tot)
    GL['Tcache'] = {}
    # ---- windows and cell integrals
    win = GM.windows()
    GL['wts'] = {}
    for nm in ('I', 'O'):
        for i in range(28):
            w = win[nm][i]
            GL['wts'][(nm, i)] = window_weights(w) if len(w) else [acb(0)] * NCY
    GL['CI'] = cell_integrals(log)
    # check the DFT convention once
    test = dft([acb(1), acb(2), acb(3)])
    ref = acb(1) + 2 * acb(Q(-2 * 5, NCY)).exp_pi_i() + 3 * acb(Q(-4 * 5, NCY)).exp_pi_i()
    assert (test[5] - ref).abs_upper() < arb('1e-25')
    tot = {}
    blocks = {}
    with Pool(nproc) as pool:
        for i_cut, nkept, res, dbg in pool.imap_unordered(do_cut, range(28)):
            vals = {key: C.from10(v) for key, v in res.items()}
            for key, v in vals.items():
                tot[key] = tot.get(key, arb(0)) + v
                if key.endswith('v'):
                    blocks.setdefault(key, [arb(0)] * 4)
                    blocks[key][i_cut // 7] = blocks[key][i_cut // 7] + v
            log(f"cut {i_cut}: {nkept} frequencies kept, L0 <= {dbg[0]:.6f}, V0 <= {dbg[1]:.1f}; " +
                " ".join(f"{key}={float(v)*1e6:.7f}" for key, v in vals.items()))
    # ---- small cuts
    g2 = lambda x: (lambda g: g * g)(gfun(x))
    l1F = max(sum(abs(v) for v in col) for col in ([at(knF, F, a, t) for a in range(4)] for t in [lowq] + [t for t in knF if t > lowq]))
    l1U = max(sum(abs(v) for v in col) for col in ([at(knU, Up, a, t) for a in range(4)] for t in [lowq] + [t for t in knU if t > lowq]))
    assert l1F < 23 and l1U < 23
    NR = 28660
    I0 = riemann_upper(g2, Yq, NR)
    tsum = arb(0)
    Jlast = None
    for j in range(1, 19):
        lj = A(Q(7, 1000)) / (A(Q(103, 100)) ** j)
        Jj = riemann_upper(lambda x: g2(x) * U((-15 * x / lj).exp()).union(arb(1) / 15).abs_upper(), Yq, NR)
        tsum += Jj ** (k - 1) * (1 if j < 18 else 263)
    tinyS = U(k * 46 ** 2 * (A(Q(15 * 1545, 1000))).exp() * I0 * tsum)
    tv = arb(0)
    for r_ in range(331):
        l = A(Q(7, 1000)) * (A(Q(40, 41)) ** min(r_, 25))             # J is increasing in l: use l_25 for r >= 25
        if r_ <= 25:
            Jr = riemann_upper(lambda x: g2(x) * U((-14 * x / l).exp()).union(arb(1) / 14).abs_upper(), Yq, NR)
        tv += Jr ** (k - 2)
    tinyV = {H: U(k * arb(k).log() / (k - 1) * (max(sup[H], arb(v0)) ** 2) * k * A(Q(21525, 1000)).exp() * I0 * tv)
             for H, v0 in (('F', '4.2'), ('U', '2.1'))}
    m_ = U(tot['FI'] + tot['FO'] + tinyS); n_ = U(tot['UI'] + tinyS); j_ = U(tot['JI'] + tot['FO'] + tinyS)
    SF = U(tot['FIv'] + tot['FOv'] + tinyV['F']); SU = U(tot['UIv'] + tinyV['U'])
    log("CERTIFIED upper bounds, in millionths:")
    log(f"  slab sums FI {float(tot['FI'])*1e6:.7f}  UI {float(tot['UI'])*1e6:.7f}  JI {float(tot['JI'])*1e6:.7f}  FO {float(tot['FO'])*1e6:.7f}; small cuts {float(tinyS)*1e6:.5f}")
    log(f"  m < {float(m_)*1e6:.5f}   n < {float(n_)*1e6:.5f}   j < {float(j_)*1e6:.5f}")
    for key in ('FIv', 'FOv', 'UIv'):
        log(f"  blocks {key}: " + " ".join(f"{float(v)*1e6:.6f}" for v in blocks[key]))
    log(f"  small cuts for S_F {float(tinyV['F'])*1e6:.5f}, S_U {float(tinyV['U'])*1e6:.5f};  S_F < {float(SF)*1e6:.5f}   S_U < {float(SU)*1e6:.5f}")
    t1 = 2 * (k * A(Yq) * m_ * SF).sqrt(); t2 = 2 * (k * A(XPq) * n_ * SU).sqrt()
    loss = t1 + t2 + (13 + A(Dq)) * m_ + Dp * n_ + (26 + D1) * j_
    log("  loss terms: " + " ".join(f"{float(U(x))*1e6:.4f}" for x in (t1, t2, (13 + A(Dq)) * m_, Dp * n_, (26 + D1) * j_)))
    log(f"CERTIFIED: mask loss < {U(loss)}   (k={k}, prices {variant})")


if __name__ == "__main__":
    main()
