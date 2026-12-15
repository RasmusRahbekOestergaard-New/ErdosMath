"""Rigorous enclosure (ball arithmetic, python-flint / Arb) of the prime-side functional of the 158 manuscript

    P(F,U) - |F|^2 = 2<EF,EU> - |sqrt(q) EF|^2 - |EU/sqrt(p)|^2 - |F|^2

for k sites, the printed profiles and a given exact price table (default: 36 sites, rows S74..S81 removed,
re-allocated shares).  It restates Proposition `unmarked:bound` of the manuscript for these parameters and
certifies it.  Every number is an Arb ball; every truncation is bounded explicitly:

 E1  true density rho_K -> truncated Fourier inversion D_K (nu <= 800): periodisation + tail, per entry
 E2  one-site transforms A_ab(z_nu): 16-point Gauss on pieces of .00025, analytic error from a complex box bound
 E3  primitives L_i, T_i of v_i = g d phi_i: Taylor polynomials of degree 22 per cell with Cauchy remainder
 E4  final 12-point Gauss rule on each of the 3806 intervals: analytic error 2 l M eta^24 / (1 - eta)
 E5  frequencies N1 < nu <= 800 at the nodes: bounded by the sum of entry moduli (kept in the radius)

Usage: cert_pfu.py data.tex [k=36] [variant=noyoung_reopt] [nproc=4]
The manuscript's code is not run; data.tex is read as data.
"""
import sys, os, re, json
from multiprocessing import Pool
from flint import arb, acb, arb_poly, arb_series, acb_mat, fmpq, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_prices as GP

ctx.prec = 110
Q = fmpq
Yq = Q(2866, 10000); NSH = 3477; hq = Yq / NSH
CAPq = Q(14825, 100000)
CGq = Q(23680632001327476, 10 ** 15); BGq = Q(12950966720631120, 10 ** 15)
RDISK = Q(1, 1000)
CELL = Q(25, 100000)            # .00025
NU = 800; SIG = 34
N1 = 300                        # frequencies kept explicitly at the nodes
NG1 = 16; NG4 = 12; NSER = 23


def A(x):
    return arb(x) if not isinstance(x, fmpq) else arb(x.p) / arb(x.q)


def up(x):
    """upper bound of |x| as an arb with zero radius-safe value"""
    return x.abs_upper()


def gfun(t):
    """g on arb / acb / arb_series"""
    Y = A(Yq)
    return A(CGq) * (t * (-A(BGq) / 2)).exp() * (A(Q(982, 1000)) / (1 + t * (164 / Y)) + A(Q(18, 1000)) / (1 + t * (A(Q(1, 10)) / Y)))


def phifun(t):
    x = 2 * t / (t + A(Q(1, 100))) - 1
    return [x * 0 + 1, x, (3 * x * x - 1) / 2, (5 * x * x * x - 3 * x) / 2]


def dfun(t, branch):
    """branch 0: t <= cap (d = 1); branch 1: t >= cap (d = 1 - log(t/cap))"""
    if branch == 0:
        return t * 0 + 1
    return 1 - (t / A(CAPq)).log()


def box(mid, r):
    """acb box containing the closed disk of radius r about the real point mid"""
    m = A(mid); rr = A(r)
    return acb(m + arb(0, 1) * rr, arb(0, 1) * rr)


def gauss(n):
    xs = []; ws = []
    for i in range(n):
        x, w = arb.legendre_p_root(n, i, weight=True)
        xs.append(x); ws.append(w)
    return xs, ws


def read_profile(path, tag):
    rows = []
    for line in open(path):
        m = re.match(r"^%s(\d{3})\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s*$" % tag, line)
        if m:
            rows.append([int(x) for x in m.groups()])
    rows.sort()
    kn = [Q(r[1], 10 ** 15) for r in rows]
    vals = [[Q(r[2 + a], 10 ** 15) for r in rows] for a in range(4)]
    return kn, vals


PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]


def one_site(log):
    """enclosures of A_ab(z_nu), nu = 0..800, and of A_00(0)"""
    xs, ws = gauss(NG1)
    npieces = 1147
    acc = [[acb(0) for _ in PAIRS] for _ in range(NU + 1)]
    err = [arb(0) for _ in PAIRS]
    A00 = arb(0); err0 = arb(0); accm = None
    eta = A(Q(1, 8))
    two_pi = 2 * arb.pi()
    for pc in range(npieces):
        lo = CELL * pc; hi = min(CELL * (pc + 1), Yq)
        br = 1 if lo >= CAPq else 0
        mid = (lo + hi) / 2; half = (hi - lo) / 2
        # analytic bound on the disk of radius .001 about the midpoint (eta = half/r <= 1/8)
        B = box(mid, RDISK)
        gb = gfun(B); pb = phifun(B); db = dfun(B, br)
        ebound = ((A(RDISK) - A(mid)) * SIG + two_pi * NU * A(RDISK)).exp()          # |exp(-z t)| on the disk
        base_sup = up(gb * gb * db) * ebound
        err0 += 2 * A(hi - lo) * up(gb * gb * db) * eta ** (2 * NG1) / (1 - eta)
        for n_, (a, b) in enumerate(PAIRS):
            M = base_sup * up(pb[a]) * up(pb[b])
            err[n_] += 2 * A(hi - lo) * M * eta ** (2 * NG1) / (1 - eta)
        rows = []
        cols = []
        for x, w in zip(xs, ws):
            t = A(mid) + A(half) * x
            g2 = gfun(t); g2 = g2 * g2 * dfun(t, br) * w * A(half)
            ph = phifun(t)
            A00 += g2
            vals = [g2 * ph[a] * ph[b] for (a, b) in PAIRS]
            e0 = (t * (-SIG)).exp()
            # direct exponentials: repeated multiplication of complex balls would inflate the radii
            col = [acb(-2 * nu * t).exp_pi_i() * e0 for nu in range(NU + 1)]
            cols.append(col); rows.append(vals)
        M1 = acb_mat(NU + 1, NG1, [cols[j][nu] for nu in range(NU + 1) for j in range(NG1)])
        M2 = acb_mat(NG1, 10, [acb(rows[j][n_]) for j in range(NG1) for n_ in range(10)])
        accm = M1 * M2 if accm is None else accm + M1 * M2
        if pc % 200 == 0:
            log(f"one-site piece {pc}/{npieces}")
    for nu in range(NU + 1):
        for n_ in range(10):
            acc[nu][n_] = accm[nu, n_] + acb(arb(0, 1) * err[n_], arb(0, 1) * err[n_])
    A00 += arb(0, 1) * err0
    return acc, A00, err


def rho_hat(Aab, K):
    """4x4 acb matrices of rho^_K(z_nu)"""
    idx = {p: n for n, p in enumerate(PAIRS)}
    out = []
    for nu in range(NU + 1):
        An = Aab[nu]
        g = lambda a, b: An[idx[(min(a, b), max(a, b))]]
        A00 = g(0, 0); pw = A00 ** (K - 2)
        out.append([[pw * (g(a, b) * A00 + (K - 1) * g(a, 0) * g(0, b)) / K for b in range(4)] for a in range(4)])
    return out


def inversion_error(K, A00_0):
    """per-entry bound for |rho_K(s) - D_K(s)|, 0 <= s <= Y  (E1)"""
    a = A00_0.abs_upper()
    assert a < A(Q(101, 100))
    sup = 576 * A(Q(101, 100)) ** (K - 1)
    per = sup / ((A(34)).exp() - 1)
    tail = 2 * A(Q(101, 100)) ** 2 * (A(SIG) * A(Yq)).exp() * A(800) / (K - 3) * (A(1152) / (2 * arb.pi() * 800)) ** (K - 2)
    return per + tail


def taylor_tables(log):
    """per cell m (width .00025, 0 <= m < 1147) and i: polynomials in tau = t - mid for L_i and T_i, with remainders"""
    Lp = []; Tp = []
    Lent = [arb(0)] * 4; Tent = [arb(0)] * 4
    eta = A(Q(1, 8))
    vsup = arb(0)
    for m in range(1147):
        lo = CELL * m; hi = CELL * (m + 1); mid = (lo + hi) / 2
        br = 1 if lo >= CAPq else 0
        B = box(mid, RDISK)
        gb = gfun(B) * dfun(B, br); pb = phifun(B)
        Bbig = box(mid, RDISK + CELL / 2)          # contains every point within .001 of the cell
        gbig = gfun(Bbig) * dfun(Bbig, br); pbig = phifun(Bbig)
        x = arb_series([A(mid), 1], NSER)
        gs = gfun(x) * dfun(x, br); ps = phifun(x)
        tl = A(lo - mid); ell = A(hi - lo)
        Lrow = []; Trow = []; Lnew = []; Tnew = []
        for i in range(4):
            M = up(gb * pb[i])
            Mbig = up(gbig * pbig[i])
            if not (Mbig <= vsup):
                vsup = Mbig if vsup <= Mbig else vsup.union(Mbig).abs_upper()
            rem = M * eta ** NSER / (1 - eta)                     # sup of the discarded Taylor tail on the cell
            v = arb_poly((gs * ps[i]).coeffs() if i else gs.coeffs())
            V1 = v.integral(); W = V1.integral()
            c1 = Lent[i] - V1(tl)
            Lpoly = V1 + arb_poly([c1 + arb(0, 1) * rem * ell])
            Tpoly = W + arb_poly([Tent[i] - W(tl) - c1 * tl + arb(0, 1) * rem * ell * ell, c1])
            Lrow.append(Lpoly); Trow.append(Tpoly)
            th = A(hi - mid)
            Lnew.append(Lpoly(th)); Tnew.append(Tpoly(th))
        Lp.append(Lrow); Tp.append(Trow); Lent = Lnew; Tent = Tnew
    return Lp, Tp, vsup


# ---------------- globals for the workers ----------------
GL = {}


def LT(x, i_list=(0, 1, 2, 3)):
    """L_i(x), T_i(x) for an arb x in (0, Y]"""
    m = int(float(x.mid()) / 0.00025)
    for mm in (m, m - 1, m + 1):
        if 0 <= mm < 1147 and x >= GL['cell_lo'][mm] and x <= GL['cell_lo'][mm + 1]:
            tau = x - GL['cell_mid'][mm]
            return [GL['Lp'][mm][i](tau) for i in i_list], [GL['Tp'][mm][i](tau) for i in i_list]
    raise RuntimeError("cell not determined")


def erased(prof, s, b_right):
    """columns H~ (4 arbs) at the arb node s; prof = (knots, vals, Delta); b_right = right end of the s-interval (fmpq)"""
    kn, vals, Delta, knA = prof
    k = GL['k']
    m = len(kn)
    first = None
    for j in range(m):
        if kn[j] >= b_right:
            first = j; break
    if first is None:
        return [arb(0)] * 4
    acc = [[arb(0) for _ in range(4)] for _ in range(4)]
    for j in range(first, m):
        Ls, Ts = LT(knA[j] - s)
        for a in range(4):
            dj = Delta[a][j]
            if dj != 0:
                row = acc[a]
                for i in range(4):
                    row[i] += dj * Ts[i]
        if j == m - 1:
            for a in range(4):
                for i in range(4):
                    acc[a][i] += vals[a][-1] * Ls[i]
        if j == 0:
            for a in range(4):
                for i in range(4):
                    acc[a][i] -= vals[a][0] * Ls[i]
    out = [acc[0][0] + (acc[1][1] + acc[2][2] + acc[3][3]) / k]
    for a in (1, 2, 3):
        out.append(acc[a][0] * (k - 1) / k)
    return out


def density(s, which):
    """4x4 arb enclosure of D_K(s) (nu <= 800) at the arb node s"""
    R, tb = GL['rho'][which], GL['tailblock'][which]
    row = [acb(1)] + [2 * acb(2 * nu * s).exp_pi_i() for nu in range(1, N1 + 1)]
    v = acb_mat(1, N1 + 1, row) * R                    # 1 x 16
    e = (SIG * s).exp()
    return [[(v[0, 4 * a + b].real + arb(0, 1) * tb[a][b]) * e for b in range(4)] for a in range(4)]


def quad(D, x, y):
    t = arb(0)
    for a in range(4):
        for b in range(4):
            t += x[a] * D[a][b] * y[b]
    return t


def work(chunk):
    out = [arb(0)] * 4
    xs, ws = GL['g4']
    k = GL['k']
    for (a_, b_, shell, segF) in chunk:
        mid = A((a_ + b_) / 2); half = A((b_ - a_) / 2)
        qv = GL['q'][shell]; pv = GL['pd'][shell]
        s1 = arb(0); s2 = arb(0); s3 = arb(0); s4 = arb(0)
        for x, w in zip(xs, ws):
            s = mid + half * x
            Dk = density(s, 0); Dk1 = density(s, 1)
            if segF is not None:
                kn, vals = GL['F'][0], GL['F'][1]
                lam = (s - GL['F'][3][segF]) / A(kn[segF + 1] - kn[segF])
                Fs = [A(vals[a][segF]) * (1 - lam) + A(vals[a][segF + 1]) * lam for a in range(4)]
                s1 += w * quad(Dk, Fs, Fs)
            Ft = erased(GL['F'], s, b_)
            Ut = erased(GL['U'], s, b_)
            s2 += w * quad(Dk1, Ft, Ut)
            if qv != 0:
                s3 += w * quad(Dk1, Ft, Ft)
            if pv is not None and pv != 0:
                s4 += w * quad(Dk1, Ut, Ut)
        out[0] += half * s1
        out[1] += 2 * k * half * s2
        out[2] += k * A(qv) * half * s3
        if pv is not None:
            out[3] += k * A(pv) * half * s4
    assert all(o.is_finite() for o in out), 'non-finite ball in a chunk'  # mid_rad_10exp maps these to 0
    return [o.mid_rad_10exp() for o in out]


def from10(t):
    m, r, e = t
    return (arb(int(m)) + arb(0, 1) * arb(int(r))) * arb(10) ** int(e)


def main():
    datatex = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    variant = sys.argv[3] if len(sys.argv) > 3 else 'noyoung_reopt'
    nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    log = lambda *a: print(*a, flush=True)
    outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
    # ---- exact data
    recs, _ = GP.read_W(datatex)
    kw = {'ms': {}, 'noyoung_reopt': dict(drop_from=74, reopt=True)}[variant]
    phat, qhat, _ = GP.run(recs, **kw)
    json.dump(dict(variant=variant, phat=[int(x) for x in phat], qhat=[int(x) for x in qhat]),
              open(os.path.join(outdir, f'cert_prices_{variant}.json'), 'w'))
    qv = [Q(0)] + [Q(qhat[r], 10 ** 13) for r in range(1, NSH + 1)]
    pd = [None] + [(Q(10 ** 15, phat[r]) if phat[r] else None) for r in range(1, 3190)] + [Q(0)] * (NSH - 3189)
    assert all(pd[r] is not None for r in range(1, 3190)), "an inner price is infinite"
    knF, F = read_profile(datatex, 'F'); knU, U = read_profile(datatex, 'U')
    assert knF[-1] == Yq and knU[-1] < 3189 * hq

    def deltas(kn, vals):
        m = len(kn)
        out = []
        for a in range(4):
            sl = [Q(0)] + [(vals[a][j + 1] - vals[a][j]) / (kn[j + 1] - kn[j]) for j in range(m - 1)] + [Q(0)]
            out.append([sl[j + 1] - sl[j] for j in range(m)])
        return out

    DF = deltas(knF, F); DU = deltas(knU, U)
    # ---- intervals
    cuts = set([Q(0), Yq] + [hq * r for r in range(1, NSH)])
    for kn in (knF, knU):
        for t in kn:
            for c in (t, t - CAPq):
                if 0 < c < Yq:
                    cuts.add(c)
    cuts = sorted(cuts)
    intervals = []
    maxlen = Q(0)
    for a_, b_ in zip(cuts[:-1], cuts[1:]):
        mid = (a_ + b_) / 2
        shell = min(NSH, 1 + int((mid / hq).floor()))
        segF = None
        if knF[0] <= a_ and b_ <= knF[-1]:
            for j in range(len(knF) - 1):
                if knF[j] <= a_ and b_ <= knF[j + 1]:
                    segF = j; break
            assert segF is not None
        intervals.append((a_, b_, shell, segF))
        maxlen = max(maxlen, b_ - a_)
    log(f"k={k} variant={variant}: {len(intervals)} intervals, longest {float(maxlen):.3e}")
    # ---- one-site transforms (E2)
    Aab, A00_0, err1 = one_site(log)
    log("A00(0) =", A00_0, "  one-site quadrature error bounds (max over pairs):", max(err1).abs_upper())
    eps_inv = {K: inversion_error(K, A00_0) for K in (k, k - 1)}
    log("inversion error per entry: K=%d %s, K=%d %s" % (k, eps_inv[k].abs_upper(), k - 1, eps_inv[k - 1].abs_upper()))
    rhos = [rho_hat(Aab, k), rho_hat(Aab, k - 1)]
    GL['rho'] = [acb_mat(N1 + 1, 16, [R[nu][a][b] for nu in range(N1 + 1) for a in range(4) for b in range(4)]) for R in rhos]
    tb = []
    for R in rhos:
        t = [[arb(0) for _ in range(4)] for _ in range(4)]
        for nu in range(N1 + 1, NU + 1):
            for a in range(4):
                for b in range(4):
                    t[a][b] += 2 * (R[nu][a][b].real.abs_upper() + R[nu][a][b].imag.abs_upper())
        tb.append(t)
    GL['tailblock'] = tb
    log("block bound for nu in (%d, 800], largest entry: %s" % (N1, max(max(r) for r in tb[0]).abs_upper()))
    rho_sup = [max(abs(R[nu][a][b]).abs_upper() if True else 0 for nu in range(NU + 1) for a in range(4) for b in range(4)) for R in rhos]
    # ---- Taylor tables (E3)
    Lp, Tp, vsup = taylor_tables(log)
    log("sup |v_i| on the complex neighbourhoods:", vsup)
    GL.update(Lp=Lp, Tp=Tp, k=k, g4=gauss(NG4), q=qv, pd=pd,
              cell_lo=[A(CELL * m) for m in range(1148)], cell_mid=[A(CELL * m + CELL / 2) for m in range(1147)],
              F=(knF, F, DF, [A(t) for t in knF]), U=(knU, U, DU, [A(t) for t in knU]))
    GL['F'] = (knF, [[A(v) for v in row] for row in F], [[A(v) for v in row] for row in DF], [A(t) for t in knF])
    GL['U'] = (knU, [[A(v) for v in row] for row in U], [[A(v) for v in row] for row in DU], [A(t) for t in knU])
    # ---- main sums
    nch = 64
    chunks = [intervals[i::nch] for i in range(nch)]
    tot = [arb(0)] * 4
    with Pool(nproc) as pool:
        for n_, res in enumerate(pool.imap_unordered(work, chunks)):
            tot = [t + from10(r) for t, r in zip(tot, res)]
            if n_ % 8 == 7:
                log(f"chunks done {n_+1}/{nch}")
    names = ["|F|^2", "2<EF,EU>", "|sqrt q EF|^2", "|EU/sqrt p|^2"]
    for nm, t in zip(names, tot):
        log(f"finite sum {nm:16s} = {t}")
    # ---- E4: quadrature error of the 12-point rule
    def col_sup(kn, vals):
        vmax = max(abs(v) for row in vals for v in row)
        smax = max(abs((row[j + 1] - row[j]) / (kn[j + 1] - kn[j])) for row in vals for j in range(len(kn) - 1))
        return vmax, smax
    vF, sF = col_sup(knF, F); vU, sU = col_sup(knU, U)
    HF = A(vF) + A(sF) * A(RDISK); HU = A(vU) + A(sU) * A(RDISK)
    length = A(Yq) + 4 * A(RDISK)
    XF = HF * length * vsup; XU = HU * length * vsup
    ang = (1 + A(3) / k)
    Dsup = [(2 * NU + 1) * A(rs) * (SIG * (A(Yq) + A(RDISK)) + 2 * arb.pi() * NU * A(RDISK)).exp() for rs in rho_sup]
    qmax = max(qv); pmax = max(x for x in pd[1:] if x is not None)
    M = 16 * (Dsup[0] * HF * HF + Dsup[1] * ang * ang * k * (2 * XF * XU + A(qmax) * XF * XF + A(pmax) * XU * XU))
    equad = arb(0)
    for (a_, b_, shell, segF) in intervals:
        eta = A((b_ - a_) / 2) / A(RDISK)
        equad += 2 * A(b_ - a_) * M * eta ** (2 * NG4) / (1 - eta)
    log("sup bound M for the combined integrand:", M.abs_upper(), "  quadrature error (E4):", equad.abs_upper())
    # ---- E1: cost of replacing the densities
    l1F = max(sum(abs(F[a][j]) for a in range(4)) for j in range(len(knF)))
    l1U = max(sum(abs(U[a][j]) for a in range(4)) for j in range(len(knU)))
    gd = arb(0)          # int_0^Y g d  <= sqrt(A00(0) Y)
    gd = (A00_0.abs_upper() * A(Yq)).sqrt()
    eF = A(l1F) * gd * ang; eU = A(l1U) * gd * ang
    intq = sum(qv[1:]) * hq; intp = sum(x for x in pd[1:3190]) * hq
    erep = (eps_inv[k] * A(l1F) ** 2 * A(Yq)
            + eps_inv[k - 1] * k * (2 * eF * eU * A(Yq) + eF * eF * A(intq) + eU * eU * A(intp)))
    log("l1 norms of the columns: F %s U %s; int q = %s, int 1/p = %s" % (float(l1F), float(l1U), float(intq), float(intp)))
    log("cost of replacing the densities (E1):", erep.abs_upper())
    total = tot[1] - tot[0] - tot[2] - tot[3]
    lower = total - equad.abs_upper() - erep.abs_upper()
    lo = lower.mid() - lower.rad()
    log(f"finite P(F,U) - |F|^2 = {total}")
    log(f"CERTIFIED: P(F,U) - |F|^2 > {lo}   (k={k}, prices {variant})")
    lo_norm = tot[0] - equad.abs_upper() - erep.abs_upper()
    hi_norm = tot[0] + equad.abs_upper() + erep.abs_upper()
    log(f"CERTIFIED: {lo_norm.mid() - lo_norm.rad()} < |F|^2 < {hi_norm.mid() + hi_norm.rad()}")


if __name__ == "__main__":
    main()
