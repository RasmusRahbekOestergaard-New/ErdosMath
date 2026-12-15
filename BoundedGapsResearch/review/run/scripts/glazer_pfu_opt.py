"""Quadratic forms of the prime-side functional of the 158 manuscript in the knot values of the piecewise linear
profiles, and re-optimisation of the profiles (F on the manuscript's 202 knots, U on its 180 knots) for

    max over (F,U) of  ( P(F,U) - |F|^2 ) / |F|^2 .

Uses glazer_pfu.py (gate-checked against the manuscript's table at k=35).  The re-optimised numbers are
COMPUTED BUT NOT TIED TO THE MANUSCRIPT'S OTHER LEDGER LINES: the multiplier gain (+9600) and the mask loss
(-487.386) were computed by the manuscript for its printed profiles only.

Usage: glazer_pfu_opt.py path/to/data.tex k variant [bscale] [order]
   variant: ms | noyoung | noyoung_reopt        bscale: multiply the decay rate b of g by this (default 1)
"""
import sys, os
import numpy as np
import scipy.linalg as sla

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glazer_pfu as G


def knot_maps(one, knots, s, chunk=1500):
    """G_i (len(s), m), i=0..3: knot values of one scalar profile -> int_0^Y H(s+t) v_i(t) dt"""
    m = len(knots)
    dk = np.diff(knots)
    # slopes = S @ vals ; sl (m+1) with zero exterior slopes; Delta = sl[1:] - sl[:-1]
    Sm = np.zeros((m - 1, m))
    for j in range(m - 1):
        Sm[j, j] = -1 / dk[j]; Sm[j, j + 1] = 1 / dk[j]
    sl = np.vstack([np.zeros((1, m)), Sm, np.zeros((1, m))])
    Dm = sl[1:] - sl[:-1]                                    # (m, m): Delta = Dm @ vals
    out = [[] for _ in range(4)]
    for i0 in range(0, len(s), chunk):
        ss = s[i0:i0 + chunk]
        x = knots[None, :] - ss[:, None]
        L, M = one.LM(x)
        T = np.clip(x, 0, None)[None] * L - M               # (4, ns, m)
        for i in range(4):
            Gi = T[i] @ Dm
            Gi[:, -1] += L[i][:, -1]
            Gi[:, 0] -= L[i][:, 0]
            out[i].append(Gi)
    return [np.vstack(o) for o in out]


def hat_matrix(knots, s):
    m = len(knots)
    H = np.zeros((len(s), m))
    j = np.clip(np.searchsorted(knots, s, side='right') - 1, 0, m - 2)
    lam = (s - knots[j]) / (knots[j + 1] - knots[j])
    inside = (s >= knots[0]) & (s <= knots[-1])
    r = np.arange(len(s))
    H[r, j] = (1 - lam) * inside
    H[r, j + 1] = lam * inside
    return H


class Forms:
    def __init__(self, datatex, k, bscale=1.0, order=4):
        G.BG = 12.950966720631120 * bscale
        self.k = k
        self.one = G.OneSite()
        self.knF, self.F0 = G.read_profile(datatex, 'F')
        self.knU, self.U0 = G.read_profile(datatex, 'U')
        self.S, self.W, self.shell, _ = G.s_grid(self.knF, self.knU, order)
        Dk = G.density(G.rho_hat(self.one, k), self.S)
        Dk1 = G.density(G.rho_hat(self.one, k - 1), self.S)
        mF, mU = len(self.knF), len(self.knU)
        self.mF, self.mU = mF, mU
        HF = hat_matrix(self.knF, self.S)
        N = np.zeros((4 * mF, 4 * mF))
        for a in range(4):
            for b in range(4):
                N[a * mF:(a + 1) * mF, b * mF:(b + 1) * mF] = HF.T @ (HF * (self.W * Dk[:, a, b])[:, None])
        self.N = N
        GF = knot_maps(self.one, self.knF, self.S)
        GU = knot_maps(self.one, self.knU, self.S)
        self.GF, self.GU, self.Dk1 = GF, GU, Dk1

    def _E(self, Gm, c, a):
        k = self.k
        if c == 0:
            return Gm[0] if a == 0 else Gm[a] / k
        return (k - 1) / k * Gm[0] if a == c else None

    def bilinear(self, GA, GB, mA, mB, wt):
        out = np.zeros((4 * mA, 4 * mB))
        pairs = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 2), (3, 3)]
        for (c, a) in pairs:
            Ea = self._E(GA, c, a)
            for (c2, b) in pairs:
                Eb = self._E(GB, c2, b)
                out[a * mA:(a + 1) * mA, b * mB:(b + 1) * mB] += Ea.T @ (Eb * (wt * self.Dk1[:, c, c2])[:, None])
        return out

    def forms(self, q, pd):
        k = self.k
        B = 2 * k * self.bilinear(self.GF, self.GU, self.mF, self.mU, self.W)
        Cq = k * self.bilinear(self.GF, self.GF, self.mF, self.mF, self.W * q[self.shell])
        ps = pd[self.shell]
        self.inf_shells = sorted(set(self.shell[~np.isfinite(ps)].tolist()))
        Cp = k * self.bilinear(self.GU, self.GU, self.mU, self.mU, self.W * np.where(np.isfinite(ps), ps, 0.0))
        return B, Cq, Cp


def tie_ends(m):
    """basis of knot vectors with first two and last two knot values equal (the manuscript's constant end segments)"""
    Tm = np.zeros((m, m - 2))
    Tm[0, 0] = Tm[1, 0] = 1
    for j in range(2, m - 2):
        Tm[j, j - 1] = 1
    Tm[m - 2, m - 3] = Tm[m - 1, m - 3] = 1
    return sla.block_diag(Tm, Tm, Tm, Tm)


def optimise(fm, B, Cq, Cp, ridge=1e-13):
    TF, TU = tie_ends(fm.mF), tie_ends(fm.mU)
    N = TF.T @ fm.N @ TF; Bq = TF.T @ B @ TU; Q = TF.T @ Cq @ TF; C = TU.T @ Cp @ TU
    C = (C + C.T) / 2 + ridge * np.trace(C) / len(C) * np.eye(len(C))
    X = sla.solve(C, Bq.T, assume_a='pos') / 2     # B carries the factor 2 of 2<EF,EU>
    A = Bq @ X - Q - N
    A = (A + A.T) / 2
    Nr = (N + N.T) / 2 + ridge * np.trace(N) / len(N) * np.eye(len(N))
    w, V = sla.eigh(A, Nr, subset_by_index=[len(N) - 1, len(N) - 1])
    f = V[:, 0]; u = X @ f
    return w[0], TF @ f, TU @ u


def evaluate(fm, B, Cq, Cp, F, U):
    f, u = F.ravel(), U.ravel()
    m = f @ fm.N @ f
    return m, f @ B @ u, f @ Cq @ f, u @ Cp @ u


if __name__ == "__main__":
    datatex = sys.argv[1]; k = int(sys.argv[2]); variant = sys.argv[3]
    bscale = float(sys.argv[4]) if len(sys.argv) > 4 else 1.0
    order = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    fm = Forms(datatex, k, bscale, order)
    q, pd = G.prices(datatex, variant)
    B, Cq, Cp = fm.forms(q, pd)
    m, x, cq, cp = evaluate(fm, B, Cq, Cp, fm.F0, fm.U0)
    tag = f"k={k} variant={variant} bscale={bscale} order={order}"
    print(f"{tag}: printed profiles: |F|^2={m:.12f} 2<EF,EU>={x:.12f} q-cost={cq:.12f} p-cost={cp:.12f} "
          f"(P-|F|^2)/|F|^2 = {1e6*(x-cq-cp-m)/m:.3f} millionths; shells with infinite price under U: {fm.inf_shells[:5]}")
    # best U for the printed F
    C = (Cp + Cp.T) / 2 + 1e-13 * np.trace(Cp) / len(Cp) * np.eye(len(Cp))
    f0 = fm.F0.ravel()
    ub = sla.solve(C, B.T @ f0, assume_a='pos') / 2
    m2, x2, cq2, cp2 = evaluate(fm, B, Cq, Cp, f0, ub)
    print(f"{tag}: printed F, best U on the knots: {1e6*(x2-cq2-cp2-m2)/m2:.3f} millionths")
    lam, F, U = optimise(fm, B, Cq, Cp)
    m3, x3, cq3, cp3 = evaluate(fm, B, Cq, Cp, F, U)
    print(f"{tag}: re-optimised F and U: eigenvalue {1e6*lam:.3f}, re-evaluated {1e6*(x3-cq3-cp3-m3)/m3:.3f} millionths "
          f"(|F|^2={m3:.6g}, 2<EF,EU>/|F|^2={x3/m3:.6f}, q-cost {cq3/m3:.6f}, p-cost {cp3/m3:.6f})")
    np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', f'glazer_pfu_opt_k{k}_{variant}_b{bscale}.npy'),
            np.concatenate([F, U]))
