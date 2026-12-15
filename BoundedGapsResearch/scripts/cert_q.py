"""Certificate of the multiplier gain Q (Proposition `marked:bound` of the 158 manuscript restated for k sites).

Certified statement:  Q = 2 M(F,R) - (26/25) N(F,F) - (14/13) N(R,R)  >  [printed lower bound],  where M, N are the
orbit polynomials (probes:orbits) with k sites paired with the tests (kernel:test), given
  * (probes:orbits), (kernel:jumps)/(kernel:cap) (the kernels), (unmarked:inverse) (the densities), `kernel:mass`
    and `kernel:wiener` of the manuscript  (analytic statements, not verified here).
Method.  Site arrays with certified TV error come from cert_q_site.py.  Here:
  1. cells -> cyclic transform (N = 1024) by an explicit matrix product;
  2. products of transformed cell measures by the exact triangle rule; orders 12..23 are computed, their moduli
     charged, and dropped;
  3. inverse transform to the test cells, pairing with the test moments (kernel:moments) and the backgrounds
     (marked:bg) computed in Arb.
Error sources (all in the printed table):
  E1  TV error of the site arrays, propagated through the products with computed norms; cost by (kernel:wiener);
  E2  dropped orders and rounding in the products (same propagation);
  E3  rounding of the transforms and of the final sums (a-priori gamma_n bounds against absolute sums);
  E4  rounding/quadrature in the test moments (a-priori bound against absolute sums);
  E5  moving the profile knots to the mesh (manuscript, kernel:dual; sup-norm error of the test times `kernel:mass`);
  E6  frequencies numax < nu <= 800 (`kernel:mass`, `kernel:wiener`, Arb backgrounds);
  E7  error of the Fourier inversion (unmarked:inverse) (Arb bound of cert_pfu.py, `kernel:mass`).
Rounding model: IEEE double, round to nearest; a sum of n products computed in any order has error at most
gamma_n = n u/(1 - n u) times the sum of absolute values.  Constants below are generous multiples of these.

Usage: cert_q.py data.tex sitedir [k=36] [numax=191]
"""
import sys, os, json, time, math
from fractions import Fraction as Fr
from math import comb, factorial
import numpy as np
from numpy.polynomial.legendre import legvander
from flint import arb, acb, ctx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_pfu as C
import cert_marked_allow as MA
from cert_pfu import A, Q

NC = 1024; NL = 12; NL2 = 24; NTC = 222; NS = 296; NMESH = 400
H0 = Fr(MA.H_COEF[0], 10 ** 6); L0 = Fr(MA.L_COEF[0], 10 ** 6)
EPS_DFT = 1e-12; EPS_PROD = 1e-12; EPS_PAIR = 5e-11; EPS_MOM = 1e-12


def fl(x):
    return float(x.mid())


def exact_T():
    P = [MA.legendre_shifted(n) for n in range(NL2)]
    mom = [[sum(P[l][m] / (m + n + 1) for m in range(l + 1)) for n in range(2 * NL + 2)] for l in range(NL2)]
    T = np.zeros((NL2, NL, NL))
    for r in range(NL):
        for s in range(NL):
            conv = [Fr(0)] * (2 * NL + 2)
            for i in range(r + 1):
                for j in range(s + 1):
                    conv[i + j + 1] += P[r][i] * P[s][j] * Fr(factorial(i) * factorial(j), factorial(i + j + 1))
            for l in range(NL2):
                t = (2 * l + 1) * sum(conv[n] * mom[l][n] for n in range(1, r + s + 2))
                assert abs(t) <= 1 and (l <= r + s + 1 or t == 0)
                T[l, r, s] = float(t)
    return T


def roots():
    ctx.prec = 80
    out = np.empty(NC, dtype=complex)
    for n in range(NC):
        w = acb(arb(-2 * n) / NC).exp_pi_i()
        out[n] = complex(fl(w.real), fl(w.imag))
    return out


TT = exact_T()
lrs = np.add.outer(np.add.outer(np.arange(NL2), np.arange(NL)), np.arange(NL))
TEm = (TT * (lrs % 2 == 0)).reshape(NL2, NL * NL).T.copy()
TOm = (TT * (lrs % 2 == 1)).reshape(NL2, NL * NL).T.copy()
ROOT = roots()
SITE_C = np.concatenate([np.arange(NS), np.arange(NC - NS, NC)])
TEST_C = np.concatenate([np.arange(NTC), np.arange(NC - NTC, NC)])
WF = ROOT[(np.arange(NC)[:, None] * SITE_C[None, :]) % NC]                       # forward: sum_c w^(jc)
WI = np.conj(ROOT)[(TEST_C[:, None] * np.arange(NC)[None, :]) % NC] / NC          # inverse on the test cells
NZ = np.array([[(a > 0) + (b > 0) for b in range(4)] for a in range(4)])


def ang_terms(a, b):
    if a > 0 and b > 0:
        return [((a, b), (0, 0)), ((0, 0), (a, b)), ((a, 0), (0, b)), ((0, b), (a, 0))]
    if a > 0:
        return [((a, 0), (0, 0)), ((0, 0), (a, 0))]
    if b > 0:
        return [((0, b), (0, 0)), ((0, 0), (0, b))]
    return [((0, 0), (0, 0))]


def signed_cells(den, atom):
    """(n, 296, 12, 4, 4), (n, 296, 4, 4) on q >= 0 -> (n, 592, 13, 4, 4) on the cells SITE_C (exact rearrangement,
    except the atom at 0, which is a sum of two terms)"""
    n = den.shape[0]
    Fm = np.zeros((n, 2 * NS, 1 + NL, 4, 4), dtype=complex)
    sign = (-1.0) ** np.arange(NL)
    Fm[:, :NS, 1:] = den
    Fm[:, NS:, 1:] = (den.transpose(0, 1, 2, 4, 3) * sign[None, None, :, None, None])[:, ::-1]
    Fm[:, :NS, 0] += atom
    at = atom.transpose(0, 1, 3, 2)
    Fm[:, 0, 0] += at[:, 0]
    Fm[:, NS + 1:, 0] += at[:, 1:][:, ::-1]
    return Fm


class Meas:
    """transformed cell measure: arr (n, NC, 13, 4, 4) raw angular sums over m sites; e = cell-norm error bound of the
    means (uniform); nrm = bound for the cell norm of the mean entries"""

    def __init__(self, arr, e, m):
        self.arr = arr; self.e = e; self.m = m
        cn = np.abs(arr).sum(axis=2) / (float(m) ** NZ)[None, None]
        self.nrm = float(cn.max()) * (1 + 1e-12)
        self.A1 = np.abs(arr).max(axis=(3, 4)).sum(axis=2)                     # (n, NC)


def transform(cellarr, e):
    n = cellarr.shape[0]
    X = cellarr.transpose(1, 0, 2, 3, 4).reshape(2 * NS, -1)
    Xh = (WF @ X).reshape(NC, n, 1 + NL, 4, 4).transpose(1, 0, 2, 3, 4)
    s1 = float(np.abs(cellarr).sum(axis=(1, 2)).max())
    return Meas(np.ascontiguousarray(Xh), e + EPS_DFT * s1, 1)


def mprod(S, T):
    Sx, Tx = S.arr, T.arr
    n = Sx.shape[0]
    out = np.zeros_like(Sx)
    drop = np.zeros((n, NC))
    for a in range(4):
        for b in range(4):
            O = np.zeros((n, NC, NL, NL), dtype=complex)
            for (p, q) in ang_terms(a, b):
                s_ = Sx[..., p[0], p[1]]; t_ = Tx[..., q[0], q[1]]
                out[:, :, 0, a, b] += s_[:, :, 0] * t_[:, :, 0]
                out[:, :, 1:, a, b] += s_[:, :, :1] * t_[:, :, 1:] + s_[:, :, 1:] * t_[:, :, :1]
                O += s_[:, :, 1:, None] * t_[:, :, None, 1:]
            O = O.reshape(n * NC, NL * NL)
            full = ((O @ TEm).reshape(n, NC, NL2) * (1 + ROOT)[None, :, None] + (O @ TOm).reshape(n, NC, NL2) * (1 - ROOT)[None, :, None])
            out[:, :, 1:, a, b] += full[:, :, :NL]
            drop = np.maximum(drop, np.abs(full[:, :, NL:]).sum(axis=2))
    trunc = float(drop.max()) * (1 + 1e-12)
    rnd = EPS_PROD * 25 * 8 * float((S.A1 * T.A1).max())
    e = S.e * (T.nrm + T.e) + S.nrm * T.e + trunc + rnd
    return Meas(out, e, S.m + T.m), trunc, rnd


def madd(S, T):
    arr = S.arr + T.arr
    M = Meas(arr, 0.0, S.m)
    M.e = S.e + T.e + 1e-15 * M.nrm
    return M


def exp_taylor(x):
    """exp for |x| <= .35 (complex array), Taylor degree 18 by Horner; error < 2e-14"""
    assert np.abs(x).max() <= 0.35
    y = np.ones_like(x)
    for kk in range(18, 0, -1):
        y = 1 + x * y / kk
    return y


class Tests:
    def __init__(self, datatex, numax, log):
        ctx.prec = 80
        nn = numax + 1
        s0 = Q(65064868207467, 10 ** 15); Dl = (C.Yq - s0) / NMESH
        prof = {}
        mv = Fr(0); self.sup = {}; self.var = {}
        for tag, N in (('F', 201), ('U', 179)):
            kn, vals = C.read_profile(datatex, tag)
            jj = [0] + list(range(1, 2 * N - 2, 2)) + [2 * N - 2]
            assert len(jj) == len(kn)
            for x, j in zip(kn, jj):
                d = x - (s0 + j * Dl)
                mv = max(mv, abs(Fr(int(d.p), int(d.q))))
            vv = [[Fr(int(x.p), int(x.q)) for x in vals[a]] for a in range(4)]
            self.sup[tag] = max(max(abs(x) for x in v) for v in vv)
            self.var[tag] = max(abs(v[0]) + abs(v[-1]) + sum(abs(v[i + 1] - v[i]) for i in range(len(v) - 1)) for v in vv)
            node = np.zeros((4, NMESH + 1)); last = jj[-1]
            for a in range(4):
                for seg in range(len(jj) - 1):
                    j0, j1 = jj[seg], jj[seg + 1]
                    for j in range(j0, j1 + 1):
                        node[a, j] = float(vv[a][seg] + (vv[a][seg + 1] - vv[a][seg]) * Fr(j - j0, j1 - j0))
            prof[tag] = (node, last)
        self.move = float(mv) * (1 + 1e-12)
        V = np.zeros((NMESH, 2, 8))
        for off, tag in ((0, 'F'), (4, 'U')):
            node, last = prof[tag]
            for a in range(4):
                V[:last, 0, off + a] = node[a, :last]; V[:last, 1, off + a] = node[a, 1:last + 1]
        # centre exponentials E[nu, n] = exp(z (s0 + n Delta / 2)), n = 0..800
        E = np.empty((nn, 2 * NMESH + 1), dtype=complex); Eabs = np.empty(2 * NMESH + 1)
        for n in range(2 * NMESH + 1):
            t = A(s0) + n * A(Dl) / 2
            d = (34 * t).exp(); Eabs[n] = fl(d) * (1 + 1e-15)
            for nu in range(nn):
                w = acb(2 * nu * t).exp_pi_i() * d
                E[nu, n] = complex(fl(w.real), fl(w.imag))
        Dlf = float(Fr(int(Dl.p), int(Dl.q)))
        D = np.zeros((nn, NMESH + 2, 2, 2, 8, 8), dtype=complex); Dabs = np.zeros((NMESH + 2, 2, 2, 8, 8))
        for k in range(NMESH):
            i = np.arange(NMESH - k)
            VV = (V[k:][:, :, None, :, None] * V[:NMESH - k][:, None, :, None, :]).reshape(NMESH - k, -1)
            D[:, k] = Dlf * (E[:, 2 * i + k + 1] @ VV).reshape(nn, 2, 2, 8, 8)
            Dabs[k] = Dlf * (Eabs[2 * i + k + 1] @ np.abs(VV)).reshape(2, 2, 8, 8)
        self.Hmaj = 1.42 * (Dabs[:-1] + Dabs[1:]).sum(axis=(1, 2)).max(axis=0) * (1 + 1e-12)      # (8, 8)
        z = 34 + 2j * np.pi * np.arange(nn)
        lam = z * Dlf
        xs, ws = C.gauss(10); wj = np.array([fl((x + 1) / 2) for x in xs]); wwj = np.array([fl(w / 2) for w in ws])
        xs, ws = C.gauss(14); uq = np.array([fl((x + 1) / 2) for x in xs]); wq = np.array([fl(w / 2) for w in ws])

        def J(l):
            lw = l[:, None] * wj[None, :]
            Lu = np.stack([l[:, None] - lw, 1 - l[:, None] + lw], axis=-1)
            Lv = np.stack([1 - lw, lw], axis=-1)
            ex = exp_taylor(lam[:, None, None] * (lw - l[:, None] / 2)[None])
            return np.einsum('npw,w,pwu,pwv->npuv', ex, wwj, Lu, Lv, optimize=True) * l[None, :, None, None]

        def Hq(k, sg):
            J1 = J(1 - sg); J2 = J(sg)
            return (np.einsum('npuvab,npuv->npab', D[:, k], J1, optimize=True)
                    + np.einsum('npuvab,npvu->npab', D[:, k + 1], J2, optimize=True))

        mom = np.zeros((nn, NTC, 1 + NL, 8, 8), dtype=complex)
        Dq = Fr(int(Dl.p), int(Dl.q))
        for c in range(NTC):
            lo, hi = Fr(c, 1000), Fr(c + 1, 1000)
            cuts = [lo] + [m * Dq for m in range(int(lo / Dq), int(hi / Dq) + 2) if lo < m * Dq < hi] + [hi]
            ks = [int(lo / Dq)]; sgs = [float(lo / Dq - int(lo / Dq))]; us = []; wsn = []
            for a_, b_ in zip(cuts[:-1], cuts[1:]):
                k = int(a_ / Dq)
                if k >= NMESH:
                    continue
                sa = float(a_ / Dq - k); sl = float((b_ - a_) / Dq)
                ua = float((a_ - lo) * 1000); ul = float((b_ - a_) * 1000)
                ks += [k] * 14; sgs += list(np.clip(sa + sl * uq, 0.0, 1.0)); us += list(np.clip(ua + ul * uq, 0.0, 1.0)); wsn += list(ul * wq)
            Hv = Hq(np.array(ks), np.array(sgs))
            mom[:, c, 0] = Hv[:, 0]
            P = legvander(2 * np.array(us) - 1, NL - 1) * np.array(wsn)[:, None]
            mom[:, c, 1:] = np.einsum('pl,npab->nlab', P, Hv[:, 1:], optimize=True)
        FF = mom[..., :4, :4]; FU = mom[..., :4, 4:]; UF = mom[..., 4:, :4]; UU = mom[..., 4:, 4:]
        h = self.Hmaj
        hFF = h[:4, :4]; hFU = h[:4, 4:]; hUF = h[4:, :4]; hUU = h[4:, 4:]
        sym = lambda x: np.maximum(x, x.T)
        self.tests = {'FR': self._signed(FF - (FU + UF) / 2), 'FF': self._signed(FF), 'RR': self._signed(FF - FU - UF + UU)}
        # numerical error per moment (E4), symmetric in the two indices because negative q uses the transpose
        self.dnum = {'FR': EPS_MOM * sym(hFF + (hFU + hUF) / 2), 'FF': EPS_MOM * sym(hFF), 'RR': EPS_MOM * sym(hFF + hFU + hUF + hUU)}
        e34Y = float(((34 * A(C.Yq)).exp()).abs_upper())
        sF, sU, vF, vU = (float(self.sup['F']), float(self.sup['U']), float(self.var['F']), float(self.var['U']))
        raw = lambda sa, va, sb, vb: e34Y * self.move * (va * sb + sa * vb) * (1 + 1e-12)
        dFF, dFU, dUU = raw(sF, vF, sF, vF), raw(sF, vF, sU, vU), raw(sU, vU, sU, vU)
        self.dmove = {'FR': dFF + dFU, 'FF': dFF, 'RR': dFF + 2 * dFU + dUU}
        log(f"tests: knot movement <= {self.move:.4e}, sup (F,U) = {sF:.4f}, {sU:.4f}, variation = {vF:.4f}, {vU:.4f}; "
            f"sup-norm error of the tests from the movement (E5): " + ", ".join(f"{k_}: {v:.3e}" for k_, v in self.dmove.items()))
        log(f"tests: numerical error per moment (E4) <= " + ", ".join(f"{k_}: {v.max():.3e}" for k_, v in self.dnum.items()))

    @staticmethod
    def _signed(m):
        """moments on the cells TEST_C (444), slots (atom, 12 orders)"""
        n = m.shape[0]
        Tm = np.zeros((n, 2 * NTC, 1 + NL, 4, 4), dtype=complex)
        sign = (-1.0) ** np.arange(NL)
        Tm[:, :NTC] = m
        mt = m.transpose(0, 1, 2, 4, 3)
        Tm[:, NTC:, 1:] = (mt[:, :, 1:] * sign[None, None, :, None, None])[:, ::-1]
        Tm[:, NTC + 1:, 0] = mt[:, 1:, 0][:, ::-1]
        return Tm


def pair_all(M, bg, tests, dnum, k, sl):
    """pairings of one marked product (or None) with the three tests on the frequency slice sl.
    returns {test: (value, rounding bound, moment-error bound)}"""
    div = (float(k) ** NZ)
    n = bg.shape[0]
    if M is None:
        Y = np.zeros((n, 2 * NTC, 1 + NL, 4, 4), dtype=complex); Y[:, 0, 0, 0, 0] = 1.0
        val = np.zeros_like(Y); val[:, 0, 0] = bg
        aval = np.abs(val); rval = np.zeros_like(aval)
    else:
        X = M.arr.transpose(1, 0, 2, 3, 4).reshape(NC, -1)
        Y = (WI @ X).reshape(2 * NTC, n, 1 + NL, 4, 4).transpose(1, 0, 2, 3, 4)
        rY = EPS_DFT * np.abs(M.arr).sum(axis=1) / NC                                  # (n, 13, 4, 4): error of every cell coefficient
        val = np.zeros_like(Y); aval = np.zeros(Y.shape); rval = np.zeros((n, 1 + NL, 4, 4))
        abg = np.abs(bg)
        for a in range(4):
            for b in range(4):
                for (p, q) in ang_terms(a, b):
                    val[..., a, b] += Y[..., p[0], p[1]] * bg[:, q[0], q[1]][:, None, None]
                    aval[..., a, b] += np.abs(Y[..., p[0], p[1]]) * abg[:, q[0], q[1]][:, None, None]
                    rval[..., a, b] += rY[..., p[0], p[1]] * abg[:, q[0], q[1]][:, None]
    out = {}
    for nm, mom in tests.items():
        mo = mom[sl]
        per_nu = (val * mo / div).sum(axis=(1, 2, 3, 4)).real
        amo = np.abs(mo)
        rnd = EPS_PAIR * float((aval * amo / div).sum()) + float((rval[:, None] * amo / div).sum())
        dmo = float((aval * dnum[nm][None, None, None] / div).sum())
        out[nm] = (per_nu, rnd * (1 + 1e-12), dmo * (1 + 1e-12))
    return out


def main():
    datatex, sitedir = sys.argv[1], sys.argv[2]
    k = int(sys.argv[3]) if len(sys.argv) > 3 else 36
    numax = int(sys.argv[4]) if len(sys.argv) > 4 else 191
    log = lambda *a: print(*a, flush=True)
    t00 = time.time()
    nn = numax + 1
    info = json.load(open(os.path.join(sitedir, f"certq_site_{numax}.json")))
    eb = info['e_base']
    den = np.load(os.path.join(sitedir, f"certq_den_{numax}.npy"), mmap_mode='r')
    atom = np.load(os.path.join(sitedir, f"certq_atom_{numax}.npy"), mmap_mode='r')
    gam = float((k - 1) * H0)
    cs = MA.CONST + k * L0 + Fr(k * (k - 1), 2) * H0 * H0
    acs = abs(cs); csf = float(cs)
    k2, k3, k4 = k * (k - 1), k * (k - 1) * (k - 2), k * (k - 1) * (k - 2) * (k - 3)
    log(f"k = {k}, numax = {numax}, c_* = {csf:.12f}, gamma = (k-1) h_0 = {gam:.9f}")
    log("site array errors (TV, from cert_q_site.py): " + ", ".join(f"{a}: {b:.3e}" for a, b in eb.items()))

    # ---- mass vectors (kernel:mass at k sites), Wiener factors
    a = [Fr(0)] + [Fr(x, 1000) for x in MA.A_MILLI]
    da = [a[i + 1] - a[i] for i in range(9)]
    lam = [Fr(MA.L_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    eta = [Fr(MA.H_COEF[i + 1], 10 ** 6) / da[i] for i in range(9)] + [Fr(0)]
    f = [lam[i] - lam[i + 1] + (k - 1) * H0 * (eta[i] - eta[i + 1]) for i in range(9)]
    v = [eta[i] - eta[i + 1] for i in range(9)]
    wf = sum(a[i + 1] * abs(f[i]) for i in range(9)); wv = sum(a[i + 1] * abs(v[i]) for i in range(9))
    fac = Fr(17, 10) * Fr(125, 100)
    mb, mc = fac * wf, fac * wv
    md, me, mj = fac * Fr(35, 8) * wv * wv, fac * Fr(35, 8) * wf * wf, fac * Fr(35, 8) * wf * wv
    log("mass bounds (B, C1, D, E, J) by the rule of (kernel:mass) at k sites: " + ", ".join(f"{float(x):.5f}" for x in (mb, mc, md, me, mj)))
    mvec = [acs, k * mb, Fr(k2, 2) * mc * mc, Fr(0), Fr(0)]
    nvec = [acs * acs, 2 * acs * mvec[1] + k * me, 2 * acs * mvec[2] + k2 * (mb * mb + 2 * mj * mc + md * md / 2),
            k3 * (mb + md) * mc * mc, Fr(k4, 4) * mc ** 4]
    Jf = MA.J_factors(datatex)
    JF, JR, JF0, JR0 = (MA.frac_up(Jf[x]) for x in (('F', 17), ('R', 17), ('F', 0), ('R', 0)))
    Aw = 2 * JF * JR; Bw = Fr(14, 13) * JR ** 2 + Fr(26, 25) * JF ** 2
    Aw0 = 2 * JF0 * JR0; Bw0 = Fr(14, 13) * JR0 ** 2 + Fr(26, 25) * JF0 ** 2
    log(f"Wiener factors: J_17(F) < {float(JF):.4f}, J_17(R) < {float(JR):.4f}, J_0(F) < {float(JF0):.4f}, J_0(R) < {float(JR0):.4f}")

    # ---- backgrounds in Arb
    ctx.prec = 110
    Aab, A00_0, _ = C.one_site(lambda *x: None)
    bgs = []; W = []; Tl = []; inv = []; Ub = []
    for m in range(5):
        K = k - m
        rh = C.rho_hat(Aab, K)
        bg = np.zeros((nn, 4, 4), dtype=complex)
        w = arb(0); t = arb(0); ub = arb(0)
        for nu in range(C.NU + 1):
            mult = 1 if nu == 0 else 2
            big = max((mult * rh[nu][x][y]).abs_upper() for x in range(4) for y in range(4))
            if nu <= numax:
                w += big
                ub += max(mult * (rh[nu][x][y].real.rad() + rh[nu][x][y].imag.rad()) for x in range(4) for y in range(4))
                for x in range(4):
                    for y in range(4):
                        e_ = rh[nu][x][y] * mult * (K ** int(NZ[x, y]))
                        bg[nu, x, y] = complex(fl(e_.real), fl(e_.imag))
            else:
                t += big
        bgs.append(bg); W.append(MA.frac_up(w)); Ub.append(float(ub.abs_upper()) * (1 + 1e-12)); Tl.append(MA.frac_up(t)); inv.append(MA.frac_up(C.inversion_error(K, A00_0)))
    log("backgrounds: radii sums U_m < " + " ".join(f"{x:.3e}" for x in Ub))
    log("backgrounds: W_m < " + " ".join(f"{float(x):.5f}" for x in W) + f";  tails over nu > {numax}: " + " ".join(f"{float(x):.3e}" for x in Tl))
    ctx.prec = 80
    T = Tests(datatex, numax, log)
    log(f"tests done ({time.time()-t00:.0f} s)")

    # ---- products and pairings, by frequency chunks
    TERMS = ['1', 'B', 'CC', 'E', 'BB', 'JC', 'DD', 'BDCC', 'C4']
    MARK = dict(zip(TERMS, [0, 1, 2, 1, 2, 2, 2, 3, 4]))
    per_nu = {t_: {nm: np.zeros(nn) for nm in T.tests} for t_ in TERMS}
    rnd = {t_: {nm: 0.0 for nm in T.tests} for t_ in TERMS}; dmo = {t_: {nm: 0.0 for nm in T.tests} for t_ in TERMS}
    eT = {t_: 0.0 for t_ in TERMS}; trc = {t_: 0.0 for t_ in TERMS}; nrm = {}; nT = {t_: (1.0 if t_ == '1' else 0.0) for t_ in TERMS}
    chunk = 12
    for n0 in range(0, nn, chunk):
        sl = slice(n0, min(nn, n0 + chunk))
        base = [signed_cells(np.asarray(den[x, sl]), np.asarray(atom[x, sl])) for x in range(5)]      # Bl, C1, D, El, Jl
        sums = [float(np.abs(x).sum(axis=(1, 2)).max()) for x in base]
        Bm = transform(base[0] + gam * base[1], eb['Bl'] + gam * eb['C1'] + 1e-15 * (sums[0] + sums[1]))
        C1 = transform(base[1], eb['C1'])
        Dm = transform(base[2], eb['D'])
        Em = transform(base[3] + 2 * gam * base[4] + gam * gam * base[2], eb['El'] + 2 * gam * eb['Jl'] + gam * gam * eb['D'] + 1e-15 * (sums[3] + sums[4] + sums[2]))
        Jm = transform(base[4] + gam * base[2], eb['Jl'] + gam * eb['D'] + 1e-15 * (sums[4] + sums[2]))
        del base
        CC, t1, _ = mprod(C1, C1)
        prods = {'1': None, 'B': Bm, 'CC': CC, 'E': Em}
        tr = {'CC': t1}
        for nm_, (x, y) in (('BB', (Bm, Bm)), ('JC', (Jm, C1)), ('DD', (Dm, Dm)), ('BDCC', (madd(Bm, Dm), CC)), ('C4', (CC, CC))):
            prods[nm_], tr[nm_], _ = mprod(x, y)
        for nm_, M in (('B', Bm), ('C1', C1), ('D', Dm), ('E', Em), ('J', Jm)):
            nrm[nm_] = max(nrm.get(nm_, 0.0), M.nrm)
        for t_ in TERMS:
            M = prods[t_]
            if M is not None:
                eT[t_] = max(eT[t_], M.e); nT[t_] = max(nT[t_], M.nrm); trc[t_] = max(trc[t_], tr.get(t_, 0.0))
            res = pair_all(M, bgs[MARK[t_]][sl], T.tests, T.dnum, k, sl)
            for nm in T.tests:
                per_nu[t_][nm][sl] = res[nm][0]; rnd[t_][nm] += res[nm][1]; dmo[t_][nm] += res[nm][2]
        del prods, CC, Bm, C1, Dm, Em, Jm
        log(f"nu {sl.start}..{sl.stop-1} done ({time.time()-t00:.0f} s)")
    log("cell norms of the site arrays (max over nu, j, entries; compare the mass bounds): " + ", ".join(f"{a_}: {b_:.5f}" for a_, b_ in nrm.items()))
    log("errors of the marked products (cell norm of the means), and the part from dropped orders:")
    for t_ in TERMS[1:]:
        log(f"   {t_:5s} e = {eT[t_]:.3e}   dropped = {trc[t_]:.3e}")

    # ---- assemble
    val = {t_: {nm: math.fsum(per_nu[t_][nm]) for nm in T.tests} for t_ in TERMS}
    csa = float(acs)
    cM = {'1': csf, 'B': float(k), 'CC': k2 / 2}
    cN = {'E': float(k), 'BB': float(k2), 'JC': 2.0 * k2, 'DD': k2 / 2, 'BDCC': float(k3), 'C4': k4 / 4}
    fullN = {t_: 2 * csf * cM.get(t_, 0.0) + cN.get(t_, 0.0) for t_ in TERMS}
    fullN['1'] -= csf * csf
    Mv = lambda nm: math.fsum(cM[t_] * val[t_][nm] for t_ in cM)
    Nv = lambda nm: math.fsum(fullN[t_] * val[t_][nm] for t_ in TERMS)
    MFR, NFF, NRR = Mv('FR'), Nv('FF'), Nv('RR')
    Qfin = 2 * MFR - 26 / 25 * NFF - 14 / 13 * NRR
    log(f"finite contractions: M(F,R) = {MFR:.14f}   N(F,F) = {NFF:.14f}   N(R,R) = {NRR:.14f}")
    if k == 35:
        log("   manuscript (k = 35): .00995429787405 +- 5.0e-8, .00732249973749 +- 1.1e-8, .00237086570029 +- 1.1e-8")
        log(f"   differences: {MFR-.00995429787405:.3e}, {NFF-.00732249973749:.3e}, {NRR-.00237086570029:.3e}")
        # automated gate: the manuscript's certified centres must be reproduced well inside its radii
        assert numax < 191 or max(abs(MFR-.00995429787405), abs(NFF-.00732249973749), abs(NRR-.00237086570029)) < 1e-11, 'k = 35 gate failed'
    log(f"finite Q = {Qfin:.14f}")
    # error table
    wM = {t_: abs(cM.get(t_, 0.0)) for t_ in TERMS}; wN = {t_: abs(2 * csf * cM.get(t_, 0.0)) + abs(cN.get(t_, 0.0)) + (csf * csf if t_ == '1' else 0.0) for t_ in TERMS}
    Wf_ = [float(x) for x in W]
    XM = sum(wM[t_] * eT[t_] * Wf_[MARK[t_]] for t_ in TERMS); XN = sum(wN[t_] * eT[t_] * Wf_[MARK[t_]] for t_ in TERMS)
    XM2 = sum(wM[t_] * (nT[t_] + eT[t_]) * Ub[MARK[t_]] for t_ in TERMS); XN2 = sum(wN[t_] * (nT[t_] + eT[t_]) * Ub[MARK[t_]] for t_ in TERMS)
    E12 = float(Aw) * (XM + XM2) + float(Bw) * (XN + XN2)
    E3 = 2 * sum(wM[t_] * rnd[t_]['FR'] for t_ in TERMS) + 26 / 25 * sum(wN[t_] * rnd[t_]['FF'] for t_ in TERMS) + 14 / 13 * sum(wN[t_] * rnd[t_]['RR'] for t_ in TERMS)
    E3 += 1e-13 * (2 * sum(wM[t_] * abs(val[t_]['FR']) for t_ in TERMS) + 2 * sum(wN[t_] * (abs(val[t_]['FF']) + abs(val[t_]['RR'])) for t_ in TERMS)
                   + sum(1.1e-16 * nn * np.abs(per_nu[t_][nm]).sum() * 1e3 * max(wM[t_], wN[t_]) for t_ in TERMS for nm in T.tests))
    E4 = 2 * sum(wM[t_] * dmo[t_]['FR'] for t_ in TERMS) + 26 / 25 * sum(wN[t_] * dmo[t_]['FF'] for t_ in TERMS) + 14 / 13 * sum(wN[t_] * dmo[t_]['RR'] for t_ in TERMS)
    mW = float(sum(mvec[i] * W[i] for i in range(5))); nW = float(sum(nvec[i] * W[i] for i in range(5)))
    E5 = 16 * (2 * T.dmove['FR'] * mW + 26 / 25 * T.dmove['FF'] * nW + 14 / 13 * T.dmove['RR'] * nW)
    E6 = float(sum((Aw * mvec[i] + Bw * nvec[i]) * Tl[i] for i in range(5)))
    E7 = float(sum((Aw0 * mvec[i] + Bw0 * nvec[i]) * inv[i] for i in range(5)))
    errs = [('E1+E2 site arrays, dropped orders, product rounding, background radii (Wiener cost)', E12), ('E3 transforms and final sums', E3),
            ('E4 test moments, numerical', E4), ('E5 knots moved to the mesh', E5), (f'E6 frequencies {numax} < nu <= 800', E6), ('E7 Fourier inversion', E7)]
    tot = 0.0
    for nm, e_ in errs:
        e_ *= (1 + 1e-9); tot += e_
        log(f"   {nm:70s} < {e_:.4e}")
    tot *= (1 + 1e-9)
    log(f"   X_M = {XM:.3e}, X_N = {XN:.3e} (compare marked:total); background radii part {XM2:.3e}, {XN2:.3e}")
    log(f"total error < {tot:.4e}")
    lower = Qfin - tot - 1e-15
    log(f"CERTIFIED (given the listed manuscript statements): Q > {lower:.10f}   (k = {k}, frequencies <= {numax} explicit)")
    json.dump(dict(k=k, numax=numax, MFR=MFR, NFF=NFF, NRR=NRR, Qfin=Qfin, errors=dict(errs), total_error=tot, Q_lower=lower,
                   terms={t_: val[t_] for t_ in TERMS}, e_terms=eT, W=Wf_),
              open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', f'cert_q_k{k}_nu{numax}.json'), 'w'), indent=1)
    log(f"total {time.time()-t00:.0f} s")


if __name__ == "__main__":
    main()
