"""Stage 1 of the multiplier-gain computation of the 158 manuscript (chapters "The local kernels and their
pairing with the profiles" and "The gain from the ordinary multiplier"): single-site arrays.

For the five base kernels (k-independent)
    0: Bl  = sum_j fl_j K_{a_j}            (fl from the coefficients l alone)
    1: C1  = sum_j v_j  K_{a_j}
    2: D   = sum_{ij} v_i v_j  K_{a_i,a_j}
    3: El  = sum_{ij} fl_i fl_j K_{a_i,a_j}
    4: Jl  = sum_{ij} fl_i v_j  K_{a_i,a_j}
(with the fragment cap applied), weighted by g(x) g(y) phi_i(x) phi_j(y) exp(-z (x+y)/2), z = 34 + 2 pi i nu,
and pushed forward to the displacement q = x - y >= 0, this writes
    den[kernel][nu, c, l, i, j]   Legendre coefficients (order l <= 11 in u, q = (c+u)/1000) of the density
    atom[kernel][nu, c, i, j]     atoms at q = c/1000 (pair kernels only; one line y = x - d each)
The k-dependent kernels are  B = Bl + (k-1) h0 C1,  E = El + 2 (k-1) h0 Jl + ((k-1) h0)^2 D,  J = Jl + (k-1) h0 D.

Independent implementation (own quadrature: 12 Gauss nodes per displacement cell, 4 per 0.00025 in t);
the manuscript's code is not run.  Usage: glazer_marked_site.py outdir [numax=191]
"""
import sys, os
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.signal import fftconvolve

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_pfu as G

RHO = 0.14825
A_MILLI = [18, 33, 47, 62, 77, 93, 110, 135, 148]
L_COEF = np.array([-6519, 1199, 5083, 7039, 6487, 5601, 4808, 3552, 2939, 1042]) * 1e-6
H_COEF = np.array([28939, -22178, -33413, -13695, -7615, -2040, -57, 0, 0, 0]) * 1e-6
CONST = -0.009998
TT = 0.29325
DT = 0.00025
NCELL = 296
NQ = 12          # Gauss nodes per displacement cell = number of Legendre orders kept
NT = 4           # Gauss nodes per t cell


def cumulative_coeffs(l=L_COEF, hs=H_COEF):
    a = np.array([0] + A_MILLI) * 1e-3
    da = np.diff(a)
    lam = np.append(l[1:] / da, 0.0)
    eta = np.append(hs[1:] / da, 0.0)
    return lam[:-1] - lam[1:], eta[:-1] - eta[1:]          # fl_j, v_j  (j = 1..9)


def capped_basis(w):
    """the four functions multiplying (alpha, beta, gamma, c) in a row, at w > 0"""
    big = w > RHO
    ws = np.where(big, w, RHO)
    L = 1 - np.log(ws / RHO)
    m0 = np.where(big, L, 1.0)
    m1 = np.where(big, ws * L + ws - RHO, w)
    m2 = np.where(big, ws * ws * L + 2 * ws * (ws - RHO) - (ws * ws - RHO * RHO) / 2, w * w)
    mi = np.where(big, 1 / ws, 0.0)
    return m0, m1, m2, mi


def gphi(t):
    return G.g(t) * G.phis(t)            # (4, ...)


def pair_weights(fl, v):
    """for unordered pairs i<=j: weights of K_{a_i,a_j} in D, El, Jl"""
    out = []
    for i in range(9):
        for j in range(i, 9):
            mult = 1.0 if i == j else 2.0
            out.append((i, j, mult * v[i] * v[j], mult * fl[i] * fl[j],
                        fl[i] * v[i] if i == j else fl[i] * v[j] + fl[j] * v[i]))
    return out


def stage1(numax=191, l=L_COEF, hs=H_COEF, log=print):
    fl, v = cumulative_coeffs(l, hs)
    pw = pair_weights(fl, v)
    nus = np.arange(numax + 1)
    gx, gw = leggauss(NT)
    qx, qw = leggauss(NQ)
    ur = (qx + 1) / 2; om = qw / 2
    cells = np.arange(NCELL)
    nb = int(np.ceil(TT / DT)) + 1
    # regular w grid
    wreg = (np.arange(nb)[:, None] + (gx[None, :] + 1) / 2) * DT          # (nb, NT)
    breg = capped_basis(wreg)
    wgt_reg = np.tile(gw / 2 * DT, nb)
    Z = np.zeros((5, len(nus), NCELL, NQ, 4, 4), dtype=complex)
    for r in range(NQ):
        o = (1 - ur[r]) * 0.0005
        eps = 1 if o >= DT else 0
        op = o - eps * DT
        q = (cells + ur[r]) * 1e-3                                           # (NCELL,)
        # nodes: first partial cell [0, op], regular cells from op, breakpoints P_b = op + b DT
        t0 = (gx + 1) / 2 * op; w0 = gw / 2 * op
        treg = (op + wreg).ravel()
        tbp = op + np.arange(nb) * DT
        tn = np.concatenate([t0, treg, tbp])
        wn = np.concatenate([w0, wgt_reg, np.ones(nb)])
        # coefficient arrays on breakpoints
        coef = np.zeros((5, NCELL, nb, 4))         # alpha, beta, (gamma unused), c
        a0 = np.zeros((5, NCELL)); b0 = np.zeros((5, NCELL))
        for j, n in enumerate(A_MILLI):
            act = cells + 1 <= n
            cc = cells[act]
            b = 2 * (n - cc - 1) + eps
            for kern, wt in ((0, fl[j]), (1, v[j])):
                a0[kern, cc] += wt
                coef[kern, cc, b, 0] += -0.5 * wt
        for (i, j, wD, wE, wJ) in pw:
            ni, nj = A_MILLI[i], A_MILLI[j]
            m = ni * 1e-3; s = ni + nj; d = nj - ni
            wts = ((2, wD), (3, wE), (4, wJ))
            act = cells + 1 <= d
            cc = cells[act]
            if len(cc):
                bd = 2 * (d - cc - 1) + eps; bs = 2 * (s - cc - 1) + eps
                for kern, wt in wts:
                    a0[kern, cc] += wt * m
                    coef[kern, cc, bd, 1] += wt * (-3 / 8)
                    coef[kern, cc, bs, 0] += wt * (-m / 8)
                    coef[kern, cc, bs, 1] += wt * (3 / 8)
                    coef[kern, cc, bs, 3] += wt * (m * m / 16)
            act = (cells >= d) & (cells + 1 <= s)
            cc = cells[act]
            if len(cc):
                us = (s * 1e-3 - q[cc]) / 2
                bs = 2 * (s - cc - 1) + eps
                for kern, wt in wts:
                    a0[kern, cc] += wt * us
                    b0[kern, cc] += wt * (-0.5)
                    coef[kern, cc, bs, 0] += wt * (-us / 8)
                    coef[kern, cc, bs, 1] += wt * 0.5
                    coef[kern, cc, bs, 3] += wt * (us * us / 16)
        # density on the nodes
        ball = capped_basis(np.concatenate([t0, treg]))
        dens = a0[:, :, None] * ball[0][None, None, :] + b0[:, :, None] * ball[1][None, None, :]
        reg = np.zeros((5, NCELL, nb, NT))
        for p, bi in ((0, 0), (1, 1), (3, 3)):
            for node in range(NT):
                reg[..., node] += fftconvolve(coef[..., p], breg[bi][None, None, :, node], axes=2)[:, :, :nb]
        dens[:, :, NT:] += reg.reshape(5, NCELL, nb * NT)
        dens = np.concatenate([dens, -coef[..., 3]], axis=2)                 # point masses at breakpoints
        # right matrix
        gp = gphi(tn)                                                        # (4, nn)
        Bm = (gp * wn * np.exp(-34 * tn))[:, :, None] * np.exp(-2j * np.pi * tn[:, None] * nus[None, :])[None]
        Bm = Bm.transpose(1, 0, 2).reshape(len(tn), 4 * len(nus))            # (nn, 4*nu)
        Br = np.ascontiguousarray(Bm.real); Bi = np.ascontiguousarray(Bm.imag)
        for c0 in range(0, NCELL, 74):
            cs = slice(c0, c0 + 74)
            gq = gphi(tn[None, :] + q[cs, None])                             # (4, nc, nn)
            Lm = dens[:, cs, None, :] * gq.transpose(1, 0, 2)[None]          # (5, nc, 4, nn)
            sh = Lm.shape
            Lm = Lm.reshape(-1, sh[-1])
            res = (Lm @ Br + 1j * (Lm @ Bi)).reshape(5, sh[1], 4, 4, len(nus))   # kern, c, i, j, nu
            ph = np.exp(-(34 + 2j * np.pi * nus[None, :]) * q[cs, None] / 2)     # (nc, nu)
            Z[:, :, cs, r] = (res * ph[None, :, None, None, :]).transpose(0, 4, 1, 2, 3)
        log(f"stage1: displacement node {r+1}/{NQ} done")
    # Legendre projection: a_l(c) = dq (2l+1) sum_r om_r p_l(u_r) Z(u_r)
    from numpy.polynomial.legendre import legvander
    P = legvander(2 * ur - 1, NQ - 1)                                        # (r, l)
    proj = 1e-3 * (2 * np.arange(NQ) + 1)[None, :] * om[:, None] * P         # (r, l)
    den = np.einsum('rl,kncrij->knclij', proj, Z)
    # atoms at q = c/1000 from pairs with |a_i - a_j| = c
    treg0 = wreg.ravel(); wn0 = wgt_reg
    b_m0, b_m1, b_m2, _ = capped_basis(treg0)
    atom = np.zeros((5, len(nus), NCELL, 4, 4), dtype=complex)
    densA = np.zeros((5, NCELL, len(treg0)))
    for (i, j, wD, wE, wJ) in pw:
        ni, nj = A_MILLI[i], A_MILLI[j]
        m = ni * 1e-3; d = nj - ni
        sh = 4 * ni                                                          # cells of DT in m
        dd = b_m2 / 8
        tail = np.zeros_like(dd)
        tail[sh * NT:] = (-m / 4 * b_m1 - b_m2 / 8)[: len(dd) - sh * NT]
        dd = dd + tail
        for kern, wt in ((2, wD), (3, wE), (4, wJ)):
            densA[kern, d] += wt * dd
    gp = gphi(treg0)
    Bm = (gp * wn0 * np.exp(-34 * treg0))[:, :, None] * np.exp(-2j * np.pi * treg0[:, None] * nus[None, :])[None]
    Bm = Bm.transpose(1, 0, 2).reshape(len(treg0), 4 * len(nus))
    qa = cells * 1e-3
    gq = gphi(treg0[None, :] + qa[:, None])                                  # (4, c, nn)
    for kern in (2, 3, 4):
        Lm = (densA[kern][:, None, :] * gq.transpose(1, 0, 2)).reshape(-1, len(treg0))
        res = (Lm @ Bm).reshape(NCELL, 4, 4, len(nus))
        ph = np.exp(-(34 + 2j * np.pi * nus[None, :]) * qa[:, None] / 2)
        atom[kern] = (res * ph[:, None, None, :]).transpose(3, 0, 1, 2)
    return den, atom


if __name__ == "__main__":
    out = sys.argv[1]
    numax = int(sys.argv[2]) if len(sys.argv) > 2 else 191
    den, atom = stage1(numax)
    np.save(os.path.join(out, f"marked_den_{numax}.npy"), den)
    np.save(os.path.join(out, f"marked_atom_{numax}.npy"), atom)
    print("saved", den.shape, atom.shape, "abs sums per kernel:", np.abs(den).sum(axis=(1, 2, 3, 4, 5)))
