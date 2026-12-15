"""Stage S of the certificate of the multiplier gain Q: the five single-site arrays with a rigorous error bound.

For each base kernel X in (Bl, C1, D, El, Jl) (insertions L, H, H^2, L^2, LH of the 158 manuscript, section `kernel`,
with the k-dependent part (k-1) h_0 H of the linear insertion split off), each frequency nu <= numax and each pair
of angular indices i, j, the exact site measure is

    mu(dq) = push-forward to q = x - y of  K_X(x,y) g(x) g(y) phi_i(x) phi_j(y) exp(-z (x+y)/2),  z = 34 + 2 pi i nu,

restricted to the region  min(x,y) >= 0, x + y <= SMAX = .5735  (it contains all labels <= Y; inside the manuscript's
region min(x,y) <= T, so `kernel:mass` applies).  We output a piecewise polynomial approximation: Legendre orders
0..11 on each cell of width .001, and atoms at multiples of .001, as double arrays, and a number e_X with

    | mu - approximation |_TV  <=  e_X     for every nu <= numax and all i, j  (both signs of q included).

Every transcendental value is taken from an Arb table (1-dimensional grids only); the remaining arithmetic is
IEEE double with an a-priori bound EPS * (sum of absolute values of all terms), EPS = 1e-11 (the longest sum has
fewer than 20000 real terms, gamma_n < 2.3e-12, and each term is a product of at most 8 factors correct to 2^-52).
Analytic errors:  t-quadrature (8-point Gauss on cells of .00025, disc of radius .001: 2 l M eta^16/(1-eta), eta = 1/8),
interpolation in the cell variable at 20 Gauss nodes (Bernstein ellipse S = 6: L1 error <= 4 M S^-20/(1 - 1/S)),
and the discarded orders 12..19 (their computed moduli).

Usage: cert_q_site.py outdir [numax=191]
"""
import sys, os, json, time
import numpy as np
from multiprocessing import Pool
from flint import arb, acb, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_pfu as C
from cert_pfu import A, Q

ctx.prec = 80
A_MILLI = [18, 33, 47, 62, 77, 93, 110, 135, 148]
L_COEF = [-6519, 1199, 5083, 7039, 6487, 5601, 4808, 3552, 2939, 1042]
H_COEF = [28939, -22178, -33413, -13695, -7615, -2040, -57, 0, 0, 0]
NCELL = 296; NQ = 20; NKEEP = 12; NT = 8
NB = 1150                     # t cells of DT = 1/4000
NX = 1744                     # table length for x = t + q
ICAP = 593                    # rho = 593 DT
SMAX2 = 1147                  # SMAX = 1147 DT * 2 = .5735
EPS = 1e-11
DTf = 1.0 / 4000
RDISC = Q(1, 1000); ETA = 0.125
SELL = 6.0
BS0, BS1, BS3 = 1.75, 0.69, 6.81          # sup of |m0|, |m1|, |1/w| on the complex neighbourhoods used


def fl(x):
    return float(x.mid()) if isinstance(x, arb) else float(x)


def cumulative_coeffs():
    from fractions import Fraction as Fr
    a = [Fr(0)] + [Fr(x, 1000) for x in A_MILLI]
    da = [a[i + 1] - a[i] for i in range(9)]
    lam = [Fr(L_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    eta = [Fr(H_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    return [float(lam[i] - lam[i + 1]) for i in range(9)], [float(eta[i] - eta[i + 1]) for i in range(9)]


def gphi_tab(pts):
    """(4, n) doubles of g phi_i at Arb points"""
    out = np.empty((4, len(pts)))
    for n, t in enumerate(pts):
        g = C.gfun(t); ph = C.phifun(t)
        for i in range(4):
            out[i, n] = fl(g * ph[i])
    return out


def basis_tab(pts, cells):
    """m0, m1, m2, 1/w-part at Arb points w; branch decided by the cell index (cap at cell ICAP)"""
    out = np.zeros((4, len(pts)))
    rho = A(C.CAPq)
    for n, (w, m) in enumerate(zip(pts, cells)):
        if m < ICAP:
            out[0, n] = 1.0; out[1, n] = fl(w); out[2, n] = fl(w * w)
        else:
            L = 1 - (w / rho).log()
            out[0, n] = fl(L); out[1, n] = fl(w * L + w - rho)
            out[2, n] = fl(w * w * L + 2 * w * (w - rho) - (w * w - rho * rho) / 2); out[3, n] = fl(1 / w)
    return out


def gauss01(n):
    xs, ws = C.gauss(n)
    return [(x + 1) / 2 for x in xs], [w / 2 for w in ws]


XI, OM = gauss01(NT)
UR, OMQ = gauss01(NQ)
DT = A(Q(1, 4000))


def r_tables(r):
    """all Arb tables that depend on the displacement node r"""
    ctx.prec = 80
    u = UR[r]
    o = (1 - u) / 2000
    eps = 1 if o > DT else 0
    assert (o - DT).abs_lower() > 0
    op = o - eps * DT
    sh = op + u / 1000
    T = dict(eps=eps, op=fl(op), u=fl(u))
    grid = lambda off, n: [off + (m + XI[k]) * DT for m in range(n) for k in range(NT)]
    T['gxA'] = gphi_tab(grid(u / 1000, NX)).reshape(4, NX, NT)
    T['gB'] = gphi_tab(grid(op, NB)).reshape(4, NB, NT)
    T['gxB'] = gphi_tab(grid(sh, NX)).reshape(4, NX, NT)
    ptsP = [E * DT + op * XI[k] for E in range(SMAX2) for k in range(NT)]
    T['gP'] = gphi_tab(ptsP).reshape(4, SMAX2, NT)
    T['bP'] = basis_tab(ptsP, [E for E in range(SMAX2) for k in range(NT)]).reshape(4, SMAX2, NT)
    T['gxP'] = gphi_tab([(eps + 1145 + 2 * c) * DT + op * XI[k] + u / 1000 for c in range(NCELL) for k in range(NT)]).reshape(4, NCELL, NT)
    T['gbp'] = gphi_tab([op + b * DT for b in range(NB)])
    T['gxbp'] = gphi_tab([sh + b * DT for b in range(NX)])
    return r, T


def phase(ts, numax):
    """exp(-z_nu t) for Arb points ts: complex (len, numax+1)"""
    out = np.empty((len(ts), numax + 1), dtype=complex)
    for n, t in enumerate(ts):
        d = (-34 * t).exp()
        for nu in range(numax + 1):
            w = acb(-2 * nu * t).exp_pi_i() * d
            out[n, nu] = complex(fl(w.real), fl(w.imag))
    return out


def phase_job(args):
    ctx.prec = 80
    kind, lo, hi, numax = args
    if kind == 'A':
        return phase([(m + XI[k]) * DT for m in range(lo, hi) for k in range(NT)], numax)
    return phase([m * DT for m in range(lo, hi)], numax)


def sup_table():
    """Ghat[j] >= sup of |g phi_a(u)| over Re u >= j DT - .0011, |Im u| <= .0022 (all a), j < NB + 4 NCELL + 8"""
    n = NB + 4 * NCELL + 8
    raw = np.zeros(n)
    NS = 16
    for j in range(n):
        re = arb(A(Q(j, 4000) - Q(11, 10000) + Q(1, 8000)), A(Q(1, 8000)))
        best = 0.0
        for sl in range(NS):                      # slices of the imaginary part; |g phi_a| is symmetric under conjugation
            im = arb(A(Q(22 * (2 * sl + 1), 10000 * 2 * NS)), A(Q(22, 10000 * 2 * NS)))
            box = acb(re, im)
            g = C.gfun(box); ph = C.phifun(box)
            best = max(best, max(float((g * p).abs_upper()) for p in ph))
        raw[j] = best * (1 + 1e-12)
    return np.maximum.accumulate(raw[::-1])[::-1]


def main():
    out = sys.argv[1]
    numax = int(sys.argv[2]) if len(sys.argv) > 2 else 191
    log = lambda *a: print(*a, flush=True)
    t00 = time.time()
    nn = numax + 1
    flc, vc = cumulative_coeffs()
    pw = []
    for i in range(9):
        for j in range(i, 9):
            mult = 1.0 if i == j else 2.0
            pw.append((i, j, mult * vc[i] * vc[j], mult * flc[i] * flc[j], flc[i] * vc[i] if i == j else flc[i] * vc[j] + flc[j] * vc[i]))
    cells = np.arange(NCELL)
    pool = Pool(4)
    # ---- r-independent tables
    gA = gphi_tab([(m + XI[k]) * DT for m in range(NX) for k in range(NT)]).reshape(4, NX, NT)
    wpts = [(m + XI[k]) * DT for m in range(NB) for k in range(NT)]
    bas = basis_tab(wpts, [m for m in range(NB) for k in range(NT)]).reshape(4, NB, NT)
    step = 50
    PhA = np.concatenate(pool.map(phase_job, [('A', lo, min(NB, lo + step), numax) for lo in range(0, NB, step)])).reshape(NB, NT, nn)
    PhI = np.concatenate(pool.map(phase_job, [('I', lo, min(NB, lo + step), numax) for lo in range(0, NB, step)]))      # exp(-z m DT)
    Phc = phase([A(Q(c, 2000)) for c in range(NCELL)], numax)                                                          # exp(-z c/2000)
    omf = np.array([fl(x) for x in OM]); omq = np.array([fl(x) for x in OMQ])
    e34A = np.exp(-34 * (np.arange(NB)[:, None] + np.array([fl(x) for x in XI])[None, :]) * DTf) * (1 + 1e-13)        # only for error sums
    Ghat = sup_table()
    log(f"tables done ({time.time()-t00:.0f} s); Ghat[0] = {Ghat[0]:.2f}")
    # Toeplitz matrices of the basis: TO[p][k][b, m] = basis_p[m - b, k]
    idx = np.arange(NB)[None, :] - np.arange(NB)[:, None]
    TO = {p: [np.where(idx >= 0, bas[p][np.clip(idx, 0, NB - 1), k], 0.0) for k in range(NT)] for p in (0, 1, 3)}
    # r-independent right factor for the rows starting at t = 0
    RA = (gA[:, :NB, :, None] * (omf * DTf)[None, None, :, None] * PhA[None]).transpose(1, 2, 0, 3).reshape(NB * NT, 4 * nn)
    # sums for the analytic error bounds
    mm = np.arange(NB)
    Ksum = np.array([np.sum(Ghat[mm + 4 * c] * Ghat[mm] * np.exp(-34 * mm * DTf)) for c in range(NCELL)]) * (1 + 1e-12)
    fac_t = 2 * DTf * ETA ** 16 / (1 - ETA) * np.exp(2 * np.pi * numax * 1e-3 + 0.034) * (1 + 1e-12)
    K0 = fac_t * Ksum * np.exp(-17 * cells * 1e-3)
    KU = 7.0 * (DTf * Ksum + 1e-3 * Ghat[4 * cells] * Ghat[0]) * np.exp(-17 * cells * 1e-3) * (1 + 1e-12)
    PM0 = 7.0 * Ghat[4 * cells] * Ghat[0] * np.exp(-17 * cells * 1e-3)
    fac_u = 4 * SELL ** -20 / (1 - 1 / SELL) * (1 + 1e-12)

    rt = dict(pool.map(r_tables, range(NQ)))
    log(f"r tables done ({time.time()-t00:.0f} s)")
    Z = np.zeros((5, nn, NCELL, NQ, 4, 4), dtype=complex)
    node_err = np.zeros((5, NCELL, NQ)); Mu = np.zeros((5, NCELL))
    for r in range(NQ):
        T = rt[r]; eps = T['eps']; op = T['op']; u = T['u']
        Ec = eps + 1145 - 2 * cells
        coef = np.zeros((5, NCELL, NB, 4)); cab = np.zeros((5, NCELL, NB, 4)); csup = np.zeros((5, NCELL, 4))
        a0 = np.zeros((5, NCELL)); b0 = np.zeros((5, NCELL)); a0a = np.zeros((5, NCELL)); b0a = np.zeros((5, NCELL)); a0s = np.zeros((5, NCELL))

        def addc(kern, cc, b, p, val, aval, sval):
            coef[kern, cc, b, p] += val; cab[kern, cc, b, p] += aval; csup[kern, cc, p] += sval
        for j, n in enumerate(A_MILLI):
            cc = cells[cells + 1 <= n]
            b = 2 * (n - cc - 1) + eps
            for kern, wt in ((0, flc[j]), (1, vc[j])):
                a0[kern, cc] += wt; a0a[kern, cc] += abs(wt); a0s[kern, cc] += abs(wt)
                addc(kern, cc, b, 0, -0.5 * wt, 0.5 * abs(wt), 0.5 * abs(wt))
        USUP = 0.15
        for (i, j, wD, wE, wJ) in pw:
            ni, nj = A_MILLI[i], A_MILLI[j]
            m = ni * 1e-3; s = ni + nj; d = nj - ni
            wts = ((2, wD), (3, wE), (4, wJ))
            cc = cells[cells + 1 <= d]
            if len(cc):
                bd = 2 * (d - cc - 1) + eps; bs = 2 * (s - cc - 1) + eps
                for kern, wt in wts:
                    aw = abs(wt)
                    a0[kern, cc] += wt * m; a0a[kern, cc] += aw * m; a0s[kern, cc] += aw * m
                    addc(kern, cc, bd, 1, wt * (-3 / 8), aw * 3 / 8, aw * 3 / 8)
                    addc(kern, cc, bs, 0, wt * (-m / 8), aw * m / 8, aw * m / 8)
                    addc(kern, cc, bs, 1, wt * (3 / 8), aw * 3 / 8, aw * 3 / 8)
                    addc(kern, cc, bs, 3, wt * (m * m / 16), aw * m * m / 16, aw * m * m / 16)
            cc = cells[(cells >= d) & (cells + 1 <= s)]
            if len(cc):
                us = ((s - cc) - u) / 2000
                ua = np.abs(us) + 1e-5
                bs = 2 * (s - cc - 1) + eps
                for kern, wt in wts:
                    aw = abs(wt)
                    a0[kern, cc] += wt * us; a0a[kern, cc] += aw * ua; a0s[kern, cc] += aw * USUP
                    b0[kern, cc] += wt * (-0.5); b0a[kern, cc] += aw * 0.5
                    addc(kern, cc, bs, 0, wt * (-us / 8), aw * ua / 8, aw * USUP / 8)
                    addc(kern, cc, bs, 1, wt * 0.5, aw * 0.5, aw * 0.5)
                    addc(kern, cc, bs, 3, wt * (us * us / 16), aw * ua * ua / 16, aw * USUP ** 2 / 16)
        mask = (np.arange(NB)[None, :] < Ec[:, None])                       # (c, m): cell m lies below t_end
        dens = np.zeros((5 * NCELL, NB, NT)); dabs = np.zeros((5 * NCELL, NB, NT))
        for p in (0, 1, 3):
            cp = coef[..., p].reshape(-1, NB); ca = cab[..., p].reshape(-1, NB)
            for k in range(NT):
                dens[:, :, k] += cp @ TO[p][k]; dabs[:, :, k] += ca @ np.abs(TO[p][k])
        dens = dens.reshape(5, NCELL, NB, NT) * mask[None, :, :, None]
        dabs = dabs.reshape(5, NCELL, NB, NT) * mask[None, :, :, None]
        densA = (a0[:, :, None, None] * bas[0][None, None] + b0[:, :, None, None] * bas[1][None, None]) * mask[None, :, :, None]
        dabsA = (a0a[:, :, None, None] * np.abs(bas[0])[None, None] + b0a[:, :, None, None] * np.abs(bas[1])[None, None]) * mask[None, :, :, None]
        # partial cell [Ec DT, Ec DT + op] of the rows starting at 0
        bP = T['bP']
        dP = a0[:, :, None] * bP[0][Ec][None] + b0[:, :, None] * bP[1][Ec][None]                     # (5, c, k)
        dPa = a0a[:, :, None] * np.abs(bP[0][Ec])[None] + b0a[:, :, None] * np.abs(bP[1][Ec])[None]
        pm = -coef[..., 3]; pma = cab[..., 3]                                                         # point masses at breakpoints
        # right factors
        phop = np.array([complex(fl(w.real), fl(w.imag)) for w in
                         [acb(-2 * nu * A(op)).exp_pi_i() * (-34 * A(op)).exp() for nu in range(nn)]])   # exp(-z op), op as double
        RB = (T['gB'][:, :, :, None] * (omf * DTf)[None, None, :, None] * PhA[None] * phop[None, None, None, :]).transpose(1, 2, 0, 3).reshape(NB * NT, 4 * nn)
        Rpm = (T['gbp'][:, :, None] * PhI[None] * phop[None, None, :]).transpose(1, 0, 2).reshape(NB, 4 * nn)
        R = np.concatenate([RA, RB, Rpm], axis=0)
        Rr = np.ascontiguousarray(R.real); Ri = np.ascontiguousarray(R.imag)
        # partial-cell phases exp(-z op xi_k)
        php = np.array([[complex(fl(w.real), fl(w.imag)) for w in
                         [acb(-2 * nu * A(op) * XI[k]).exp_pi_i() * (-34 * A(op) * XI[k]).exp() for nu in range(nn)]] for k in range(NT)])
        phu = np.array([complex(fl(w.real), fl(w.imag)) for w in
                        [acb(-2 * nu * A(u) / 2000).exp_pi_i() * (-34 * A(u) / 2000).exp() for nu in range(nn)]])
        rabsA = (gA[0, :NB] * omf * DTf * e34A).ravel(); rabsB = (T['gB'][0] * omf * DTf * e34A).ravel() * np.exp(-34 * op)
        rabsP = T['gbp'][0] * np.exp(-34 * np.arange(NB) * DTf) * np.exp(-34 * op) * (1 + 1e-13)
        for c0 in range(0, NCELL, 74):
            cs = slice(c0, c0 + 74); cc = cells[cs]; nc = len(cc)
            ix = np.minimum(np.arange(NB)[None, :] + 4 * cc[:, None], NX - 1)  # clipped entries are masked                                          # (nc, NB)
            gxa = T['gxA'][:, ix]; gxb = T['gxB'][:, ix]                                               # (4, nc, NB, NT)
            gxp = T['gxbp'][:, ix]                                                                     # (4, nc, NB)
            LA = densA[:, cs, None] * gxa.transpose(1, 0, 2, 3)[None]                                  # (5, nc, 4, NB, NT)
            LB = dens[:, cs, None] * gxb.transpose(1, 0, 2, 3)[None]
            LP = pm[:, cs, None] * gxp.transpose(1, 0, 2)[None]                                        # (5, nc, 4, NB)
            L = np.concatenate([LA.reshape(5 * nc * 4, -1), LB.reshape(5 * nc * 4, -1), LP.reshape(5 * nc * 4, -1)], axis=1)
            res = (L @ Rr + 1j * (L @ Ri)).reshape(5, nc, 4, 4, nn)
            # partial cell
            gPj = T['gP'][:, Ec[cs]]                                                                   # (4, nc, k)
            pe = PhI[Ec[cs]]                                                                           # (nc, nu)
            part = np.einsum('xck,ick,jck,k,kn->xcijn', dP[:, cs], T['gxP'][:, cs], gPj, omf * op, php) * pe[None, :, None, None, :]
            tot = (res + part) * (Phc[cs][None, :, None, None, :] * phu[None, None, None, None, :])
            Z[:, :, cs, r] = tot.transpose(0, 4, 1, 2, 3)
            # absolute sums (majorant of every term), then the node error
            Aabs = ((dabsA[:, cs] * np.abs(gxa[0])[None]).reshape(5, nc, -1) @ rabsA
                    + (dabs[:, cs] * np.abs(gxb[0])[None]).reshape(5, nc, -1) @ rabsB
                    + (pma[:, cs] * np.abs(gxp[0])[None]) @ rabsP
                    + np.einsum('xck,ck,ck,k->xc', dPa[:, cs], np.abs(T['gxP'][0, cs]), np.abs(gPj[0]), omf * op) * np.exp(-34 * Ec[cs] * DTf)[None])
            Aabs *= np.exp(-17 * (cc + u) * 1e-3)[None] * (1 + 1e-12)
            dsup = a0a[:, cs] * BS0 + b0a[:, cs] * BS1 + cab[:, cs, :, 0].sum(2) * BS0 + cab[:, cs, :, 1].sum(2) * BS1 + cab[:, cs, :, 3].sum(2) * BS3
            node_err[:, cs, r] = EPS * Aabs + dsup * K0[cs][None]
            dsu = a0s[:, cs] * BS0 + b0a[:, cs] * BS1 + csup[:, cs, 0] * BS0 + csup[:, cs, 1] * BS1
            Mu[:, cs] = np.maximum(Mu[:, cs], dsu * KU[cs][None] + csup[:, cs, 3] * (BS3 * KU[cs] + PM0[cs])[None])
        log(f"node {r+1}/{NQ} done ({time.time()-t00:.0f} s)")
    del R, Rr, Ri, RA, RB
    # ---- Legendre projection (20 orders), keep 12
    P = np.array([[fl((2 * UR[r] - 1).legendre_p(l)) for l in range(NQ)] for r in range(NQ)])
    proj = 1e-3 * (2 * np.arange(NQ) + 1)[None, :] * omq[:, None] * P
    den = np.einsum('rl,kncrij->knclij', proj, Z)
    drop = np.abs(den[:, :, :, NKEEP:]).sum(axis=3).max(axis=(1, 3, 4)) * (1 + 1e-12)               # (5, c)
    zmax = np.abs(Z).max(axis=(1, 3, 4, 5))
    cell_err = 1e-3 * node_err.max(axis=2) + 1e-3 * fac_u * Mu + drop + 2e-12 * 1e-3 * zmax
    den = np.ascontiguousarray(den[:, :, :, :NKEEP])
    # ---- atoms (unshifted grid; t <= (1147 - 2d) DT)
    atom = np.zeros((5, nn, NCELL, 4, 4), dtype=complex)
    dA = np.zeros((5, NCELL, NB, NT)); dAa = np.zeros((5, NCELL, NB, NT)); dAs = np.zeros((5, NCELL))
    for (i, j, wD, wE, wJ) in pw:
        ni, nj = A_MILLI[i], A_MILLI[j]
        m = ni * 1e-3; d = nj - ni; sh = 4 * ni
        dd = bas[2] / 8; da_ = np.abs(bas[2]) / 8
        tail = np.zeros_like(dd); taila = np.zeros_like(dd)
        tail[sh:] = (-m / 4 * bas[1] - bas[2] / 8)[:NB - sh]; taila[sh:] = (m / 4 * np.abs(bas[1]) + np.abs(bas[2]) / 8)[:NB - sh]
        for kern, wt in ((2, wD), (3, wE), (4, wJ)):
            dA[kern, d] += wt * (dd + tail); dAa[kern, d] += abs(wt) * (da_ + taila); dAs[kern, d] += abs(wt) * 0.1
    maskA = (np.arange(NB)[None, :] < (SMAX2 - 2 * cells)[:, None])
    dA *= maskA[None, :, :, None]; dAa *= maskA[None, :, :, None]
    RAt = (gA[:, :NB, :, None] * (omf * DTf)[None, None, :, None] * PhA[None]).transpose(1, 2, 0, 3).reshape(NB * NT, 4 * nn)
    ix = np.minimum(np.arange(NB)[None, :] + 4 * cells[:, None], NX - 1)
    gq = gA[:, ix]                                                                                     # (4, c, NB, NT)
    atom_err = np.zeros((5, NCELL))
    rabsA = (gA[0, :NB] * omf * DTf * e34A).ravel()
    for kern in (2, 3, 4):
        Lm = (dA[kern][:, None] * gq.transpose(1, 0, 2, 3)).reshape(NCELL * 4, -1)
        res = (Lm @ RAt.real + 1j * (Lm @ RAt.imag)).reshape(NCELL, 4, 4, nn)
        atom[kern] = (res * Phc[:, None, None, :]).transpose(3, 0, 1, 2)
        Aabs = (dAa[kern] * np.abs(gq[0])).reshape(NCELL, -1) @ rabsA * np.exp(-17 * cells * 1e-3) * (1 + 1e-12)
        atom_err[kern] = EPS * Aabs + dAs[kern] * K0
    e_base = 2 * (cell_err.sum(axis=1) + atom_err.sum(axis=1)) * (1 + 1e-12)
    names = ['Bl', 'C1', 'D', 'El', 'Jl']
    np.save(os.path.join(out, f"certq_den_{numax}.npy"), den)
    np.save(os.path.join(out, f"certq_atom_{numax}.npy"), atom)
    info = dict(numax=numax, e_base=dict(zip(names, e_base.tolist())),
                parts={nm: dict(rounding_and_tquad=float(2e-3 * node_err.max(axis=2)[n].sum()), interpolation=float(2e-3 * fac_u * Mu[n].sum()),
                                dropped_orders=float(2 * drop[n].sum()), atoms=float(2 * atom_err[n].sum()),
                                abs_coeff_sum=float(2 * (np.abs(den[n]).sum(axis=2).max(axis=(0, 2, 3)).sum() + np.abs(atom[n]).max(axis=(0, 2, 3)).sum())))
                       for n, nm in enumerate(names)})
    json.dump(info, open(os.path.join(out, f"certq_site_{numax}.json"), 'w'), indent=1)
    log(json.dumps(info, indent=1))
    log(f"total {time.time()-t00:.0f} s")


if __name__ == "__main__":
    main()
