"""Several one-position probes L^(a) = sum_i sum_{d|n+h_i} mu(d)(1 - log d/(rho_a log R))_+ in the one-hit model.
Same model, units and normalisation as onehit_probe.py (which has the single-probe case and the formulas).
Mixed forms:  <L^(a) A, L^(b) B> = k^2 int Phi d(kappa_a*kappa_b) + k int_0^{min rho} dr int Psi_r d(kappa_a^r*kappa_b^r).
D = w^T P w with w = (F, U, L^(1)F, L^(1)U, ..., L^(m)F, L^(m)U), P >= 0 and P >= K_tau, where
K_tau = K_0 + sum_{a<b} tau_ab (w_{F,a} w_{U,b} - w_{U,a} w_{F,b}) represents H = 2FU - U^2 (L^(0) = 1).
Usage: onehit_probe_multi.py k eps n rho1,rho2,...
"""
import sys
import numpy as np
import onehit_probe as op
from onehit_probe import Basis, G0, Jform, Phi, Psi, pieces, clip, tri_nodes, gl01, sgl


def dbl2(fun, A, B, rho1, rho2, q1, q2):
    d0 = A.c - B.c
    tot = 0
    for (s1, x10, x11, e10, e11) in pieces(q1):
        for (s2, x20, x21, e20, e21) in pieces(q2):
            xa, xb, xc = x11, x21, x10 + x20
            ea, eb, ec = e11, e21, e10 + e20
            sq = [(0.0, 0.0), (q1, 0.0), (q1, q2), (0.0, q2)]
            sq = clip(sq, xa, xb, A.c - xc)
            if len(sq) >= 3:
                sq = clip(sq, ea, eb, B.c - ec)
            if len(sq) < 3:
                continue
            for sgn in (+1, -1):
                pg = clip(sq, sgn * (xa - ea), sgn * (xb - eb), sgn * (d0 - (xc - ec)))
                if len(pg) < 3:
                    continue
                t1, t2, w = tri_nodes(pg)
                if len(w) == 0:
                    continue
                tot = tot + s1 * s2 / (rho1 * rho2) * np.einsum('p,pab->ab', w, fun(xc + xa * t1 + xb * t2, ec + ea * t1 + eb * t2))
    return tot


def mixed(A, B, k, rho1, rho2):
    ph = lambda xi, eta: Phi(A, B, k, xi, eta)
    part1 = dbl2(ph, A, B, rho1, rho2, rho1, rho2)
    rmax = min(rho1, rho2)
    br = {0.0, rmax}
    for s1 in (-1, 0, 1):
        for s2 in (-1, 0, 1):
            if s1 + s2 != 0:
                for tgt in (A.c - B.c, B.c - A.c, A.c, B.c, 0.0):
                    r = (s1 * rho1 + s2 * rho2 - tgt) / (s1 + s2)
                    if 1e-12 < r < rmax - 1e-12:
                        br.add(r)
    br = sorted(br)
    t, w = gl01(op.NR)
    part2 = 0
    for lo, hi in zip(br[:-1], br[1:]):
        for tt, ww in zip(t, w):
            r = lo + (hi - lo) * tt
            part2 = part2 + (hi - lo) * ww * dbl2(lambda xi, eta: Psi(A, B, k, xi, eta, r), A, B, rho1, rho2, rho1 - r, rho2 - r)
    return k * k * part1 + k * part2


def all_forms(A, B, k, rhos):
    m = len(rhos)
    G = {(0, 0): G0(A, B, k)}
    ph = lambda xi, eta: Phi(A, B, k, xi, eta)
    for a in range(m):
        G[(0, a + 1)] = k * sgl(ph, A, B, rhos[a])
        for b in range(a, m):
            G[(a + 1, b + 1)] = mixed(A, B, k, rhos[a], rhos[b])
    for (a, b) in list(G):
        G[(b, a)] = G[(a, b)]
    return G


def solve(k, cF, cU, rhos, n, verbose=False, cache=None):
    import scipy.linalg as sl
    from scipy.optimize import minimize
    m = len(rhos); M = m + 1
    F = Basis(cF, n, k); U = Basis(cU, n, k)
    FF = all_forms(F, F, k, rhos); FU = all_forms(F, U, k, rhos); UU = all_forms(U, U, k, rhos)
    JFU = Jform(F, U, k); JUU = Jform(U, U, k)
    N = 2 * n
    A = np.zeros((N, N)); A[:n, n:] = JFU; A[n:, :n] = JFU.T; A[n:, n:] = -JUU
    # index of w: (side, a) -> 2*a + side, side 0 = F, 1 = U
    dim = 2 * M
    K0 = np.zeros((dim, dim)); K0[0, 1] = K0[1, 0] = 1.0; K0[1, 1] = -1.0
    rel = []
    for a in range(M):
        for b in range(a + 1, M):
            R = np.zeros((dim, dim))
            R[2 * a, 2 * b + 1] = R[2 * b + 1, 2 * a] = 1.0
            R[2 * a + 1, 2 * b] = R[2 * b, 2 * a + 1] = -1.0
            rel.append(R)

    def Gamma(x, sub=None):
        f, u = x[:n], x[n:]
        G = np.zeros((dim, dim))
        for a in range(M):
            for b in range(M):
                G[2 * a, 2 * b] = f @ FF[(a, b)] @ f
                G[2 * a + 1, 2 * b + 1] = u @ UU[(a, b)] @ u
                G[2 * a, 2 * b + 1] = f @ FU[(a, b)] @ u
                G[2 * b + 1, 2 * a] = G[2 * a, 2 * b + 1]
        return (G + G.T) / 2

    # check: the whole Gram matrix of {L^(a) F_i, L^(a) U_j} must be positive semidefinite
    big = np.block([[np.block([[FF[(a, b)], FU[(a, b)]], [FU[(a, b)].T, UU[(a, b)]]]) for b in range(M)] for a in range(M)])
    gram_min = np.linalg.eigvalsh((big + big.T) / 2)[0]

    def value(xx, taus, keep):
        Gam = Gamma(xx)
        idx = [i for a in keep for i in (2 * a, 2 * a + 1)]
        Km = K0.copy()
        ti = 0
        for a in range(M):
            for b in range(a + 1, M):
                if a in keep and b in keep:
                    Km = Km + taus[ti] * rel[ti]
                ti += 1
        Gam = Gam[np.ix_(idx, idx)]; Km = Km[np.ix_(idx, idx)]
        ev = np.linalg.eigvalsh(Gam)
        if ev[0] <= 1e-13 * ev[-1]:
            Gam = Gam + (1e-13 * ev[-1] - min(ev[0], 0)) * np.eye(len(Gam))
        Lc = np.linalg.cholesky(Gam)
        e = np.linalg.eigvalsh(Lc.T @ Km @ Lc)
        return (xx @ A @ xx) / e[e > 0].sum()

    Bn = np.zeros((N, N)); Bn[:n, :n] = FF[(0, 0)]; Bn[n:, n:] = UU[(0, 0)]
    Kb = JFU @ np.linalg.solve(JUU, JFU.T)
    e0, V0 = sl.eigh((Kb + Kb.T) / 2, FF[(0, 0)])
    M0 = e0[-1]
    f0 = V0[:, -1]; x0 = np.concatenate([f0, np.linalg.solve(JUU, JFU.T @ f0)])
    x0 = x0 / np.sqrt(x0 @ Bn @ x0)
    nt = len(rel)

    def optimise(keep, starts):
        bestv, bestz = -np.inf, None
        for z0 in starts:
            fun = lambda z: -value(z[:N] / np.sqrt(z[:N] @ Bn @ z[:N]), z[N:], keep)
            z = z0.copy(); cur = -fun(z)
            for rep in range(8):
                res = minimize(fun, z, method='BFGS', options=dict(gtol=1e-12, maxiter=4000))
                res2 = minimize(fun, res.x if res.fun < -cur else z, method='Nelder-Mead',
                                options=dict(xatol=1e-11, fatol=1e-15, maxiter=60000, adaptive=True))
                new = max(-res.fun, -res2.fun)
                if new > cur:
                    z = res.x if -res.fun >= -res2.fun else res2.x
                if new < cur + 1e-11:
                    break
                cur = new
            cur = -fun(z)
            if verbose:
                print(f"   keep={keep}: value {cur:.9f}", flush=True)
            if cur > bestv:
                bestv, bestz = cur, z.copy()
        bestz[:N] /= np.sqrt(bestz[:N] @ Bn @ bestz[:N])
        return bestv, bestz
    rng = np.random.default_rng(1)
    z0 = np.concatenate([x0, np.zeros(nt)])
    out = dict(M0=M0, gram_min=gram_min)
    out['M0c'], zc = optimise([0], [z0, z0 + np.concatenate([0.05 * rng.standard_normal(N), np.zeros(nt)])])
    prev = zc
    for mm in range(1, M):                      # add the probes one at a time
        keep = list(range(mm + 1))
        starts = [prev, prev + np.concatenate([np.zeros(N), 0.01 * np.ones(nt)]), prev - np.concatenate([np.zeros(N), 0.01 * np.ones(nt)])]
        v, prev = optimise(keep, starts)
        out[f'M{mm}'] = v
    # final certificate: explicit P for the last optimum
    x, taus = prev[:N], prev[N:]
    Gam = Gamma(x)
    Km = K0 + sum(t * R for t, R in zip(taus, rel))
    e, V = np.linalg.eigh(Gam); Gh = V @ np.diag(np.sqrt(np.clip(e, 0, None))) @ V.T; Gih = np.linalg.pinv(Gh)
    e2, V2 = np.linalg.eigh(Gh @ Km @ Gh)
    P = Gih @ (V2 @ np.diag(np.clip(e2, 0, None)) @ V2.T) @ Gih
    out['final'] = (x @ A @ x) / np.trace(P @ Gam)
    out['mineig'] = (np.linalg.eigvalsh(P).min(), np.linalg.eigvalsh(P - Km).min())
    out['Gam'] = Gam; out['x'] = x; out['taus'] = taus
    return out


if __name__ == "__main__":
    k = int(sys.argv[1]); eps = float(sys.argv[2]); n = int(sys.argv[3]); rhos = [float(v) for v in sys.argv[4].split(',')]
    r = solve(k, 1 + eps, 1 - eps, rhos, n, verbose=len(sys.argv) > 5)
    s = f"k={k} cF={1+eps:.4f} cU={1-eps:.4f} n={n} rhos={rhos}: M0(D=F^2)={r['M0']:.8f} M0c(const V)={r['M0c']:.8f}"
    for mm in range(1, len(rhos) + 1):
        s += f" | +probe rho={rhos[mm-1]}: {r[f'M{mm}']:.8f} (gain {1e6*(r[f'M{mm}']/r['M0c']-1):.1f} ppm)"
    s += f" | certificate value {r['final']:.8f}, min eig P {r['mineig'][0]:.1e}, P-K {r['mineig'][1]:.1e}, Gram min eig {r['gram_min']:.1e}"
    print(s, flush=True)
