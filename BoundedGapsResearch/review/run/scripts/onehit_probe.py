"""One-hit criterion with an n-dependent multiplier, in the Maynard-Tao limit (see notes/onehit_probe_derivation.md).

Model.  Units of log R, R = x^{theta/2}.  Trial functions depend on the total only:
    F(t) = f(t_1+...+t_k) on total <= cF,   U(t) = u(t_1+...+t_k) on total <= cU   (cU <= 1, cF + cU <= 2),
probe at position i:   L_i(n) = sum_{d | n+h_i} mu(d) (1 - log d / (rho log R))_+ ,   L = sum_i L_i.
Integer-side Gram forms for A, B in {F, U} (all divided by the common factor 1/(k-1)!):
    G0(A,B) = <A,B>        = int_0^inf l^{k-1} a(l) b(l) dl
    G1(A,B) = <A, L B>     = k * int Phi d kappa
    G2(A,B) = <L A, L B>   = k^2 * int Phi d(kappa*kappa) + k * int_0^rho dr int Psi_r d(kappa^r * kappa^r)
with Phi(xi,eta) = int l^{k-1} a(l+xi) b(l+eta) dl,  Psi_r = int [W(m) - W((m-r)_+)] a'(m+xi) b'(m+eta) dm,
W(m) = m^k/k, and kappa^r = (1/rho) [ Leb on {(t,0)} + Leb on {(0,t)} - Leb on {(t, rho-r-t)} ], 0<=t<=rho-r.
Prime side:  J(A,B) = k (k-1) int_0^inf s^{k-2} A~(s) B~(s) ds,  A~(s) = int_s^inf a.
Criterion (level theta on the prime side for all moduli):   (theta/2) [2 J(F,U) - J(U,U)]  >  cost,
cost = tr(P Gamma), Gamma = Gram of w = (F, U, LF, LU), with P >= 0 and P - K_tau >= 0 (4x4, PSD), where
w^T K_tau w = 2FU - U^2 + 2 tau (F*LU - U*LF) = H identically.  So D = w^T P w >= max(H, 0) pointwise.

All integrals are Gauss-Legendre on pieces where the integrand is a polynomial, so they are exact
up to double rounding.  Basis functions are orthonormalised for G0 with mpmath.
"""
import sys
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss

NQ = 34          # Gauss points for l-integrals (exact to degree 67)
NT = 30          # Gauss points per direction on triangles / segments
NR = 30          # Gauss points per piece in r
_gl = {}


def gl01(n):
    if n not in _gl:
        x, w = leggauss(n)
        _gl[n] = ((x + 1) / 2, w / 2)
    return _gl[n]


class Basis:
    """functions p_i(x) = sum_j T[i,j] v^j x^e, v = (c - x)/c, j = 1..n, zero for x > c; orthonormal for
    int_0^c x^{k-1} p_i p_j dx."""

    def __init__(self, c, n, k, e=0):
        self.c, self.n, self.k, self.e = float(c), n, k, e
        mp.mp.dps = 80
        c_ = mp.mpf(c)
        G = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                # int_0^c x^{k-1+2e} ((c-x)/c)^{i+j+2} dx = c^{k+2e} B(k+2e, i+j+3)
                G[i, j] = c_ ** (k + 2 * e) * mp.beta(k + 2 * e, i + j + 3)
        Lc = mp.cholesky(G)
        Ti = mp.inverse(Lc)
        self.T = np.array([[float(Ti[i, j]) for j in range(n)] for i in range(n)])   # p_i = sum_j T_ij v^{j+1} x^e

    def _pow(self, x):
        v = (self.c - x) / self.c
        ok = (x <= self.c) & (x >= 0)
        v = np.where(ok, v, 0.0)
        P = np.stack([v ** (j + 1) for j in range(self.n)], axis=-1)
        dP = np.stack([-(j + 1) / self.c * v ** j for j in range(self.n)], axis=-1)
        dP = np.where(ok[..., None], dP, 0.0)
        return P, dP

    def ev(self, x):
        P, _ = self._pow(x)
        r = P @ self.T.T
        return r * (x ** self.e)[..., None] if self.e else r

    def dev(self, x):
        P, dP = self._pow(x)
        if self.e:
            return (dP @ self.T.T) * (x ** self.e)[..., None] + (P @ self.T.T) * (self.e * x ** (self.e - 1))[..., None]
        return dP @ self.T.T

    def anti(self, s):
        """A~(s) = int_s^c p_i  (only e = 0)"""
        assert self.e == 0
        v = np.where(s <= self.c, (self.c - s) / self.c, 0.0)
        P = np.stack([self.c * v ** (j + 2) / (j + 2) for j in range(self.n)], axis=-1)
        return P @ self.T.T


def G0(A, B, k):
    c = min(A.c, B.c)
    t, w = gl01(NQ)
    l = c * t
    return np.einsum('q,qa,qb->ab', c * w * l ** (k - 1), A.ev(l), B.ev(l))


def Jform(A, B, k):
    c = min(A.c, B.c)
    t, w = gl01(NQ)
    s = c * t
    return k * (k - 1) * np.einsum('q,qa,qb->ab', c * w * s ** (k - 2), A.anti(s), B.anti(s))


def Phi(A, B, k, xi, eta):
    """Phi_ab at points (xi,eta): int_0^L l^{k-1} a(l+xi) b(l+eta) dl"""
    L = np.clip(np.minimum(A.c - xi, B.c - eta), 0, None)
    t, w = gl01(NQ)
    l = L[:, None] * t[None, :]
    ww = L[:, None] * w[None, :] * l ** (k - 1)
    return np.einsum('pq,pqa,pqb->pab', ww, A.ev(l + xi[:, None]), B.ev(l + eta[:, None]))


def Psi(A, B, k, xi, eta, r):
    """int_0^L [W(m) - W((m-r)_+)] a'(m+xi) b'(m+eta) dm, W(m) = m^k/k"""
    L = np.clip(np.minimum(A.c - xi, B.c - eta), 0, None)
    t, w = gl01(NQ)
    out = 0
    m1 = np.minimum(r, L)
    for lo, hi in ((np.zeros_like(L), m1), (m1, L)):
        m = lo[:, None] + (hi - lo)[:, None] * t[None, :]
        Wt = (m ** k - np.clip(m - r, 0, None) ** k) / k
        ww = (hi - lo)[:, None] * w[None, :] * Wt
        out = out + np.einsum('pq,pqa,pqb->pab', ww, A.dev(m + xi[:, None]), B.dev(m + eta[:, None]))
    return out


# ---- geometry: pieces of kappa^r as affine maps tau -> (xi, eta) on [0, q], q = rho - r --------------------
def pieces(q):
    # (sign, xi0, xi1, eta0, eta1):  xi = xi0 + xi1*tau, eta = eta0 + eta1*tau
    return [(+1, 0.0, 1.0, 0.0, 0.0), (+1, 0.0, 0.0, 0.0, 1.0), (-1, 0.0, 1.0, q, -1.0)]


def clip(poly, a, b, c):
    """keep a*x + b*y <= c (Sutherland-Hodgman)"""
    out = []
    n = len(poly)
    for i in range(n):
        p, qv = poly[i], poly[(i + 1) % n]
        fp, fq = a * p[0] + b * p[1] - c, a * qv[0] + b * qv[1] - c
        if fp <= 0:
            out.append(p)
        if (fp < 0 < fq) or (fq < 0 < fp):
            s = fp / (fp - fq)
            out.append((p[0] + s * (qv[0] - p[0]), p[1] + s * (qv[1] - p[1])))
    return out


def tri_nodes(poly):
    """quadrature nodes/weights on a convex polygon (fan + Duffy), exact for polynomials of degree <= 2*NT-2"""
    t, w = gl01(NT)
    X, Y, Wt = [], [], []
    for i in range(1, len(poly) - 1):
        v0, v1, v2 = np.array(poly[0]), np.array(poly[i]), np.array(poly[i + 1])
        area2 = abs((v1[0] - v0[0]) * (v2[1] - v0[1]) - (v1[1] - v0[1]) * (v2[0] - v0[0]))
        if area2 < 1e-300:
            continue
        S, T = np.meshgrid(t, t, indexing='ij')
        WS, WT = np.meshgrid(w, w, indexing='ij')
        P = v0[None, None, :] + S[..., None] * (v1 - v0) + (S * T)[..., None] * (v2 - v1)
        X.append(P[..., 0].ravel()); Y.append(P[..., 1].ravel()); Wt.append((WS * WT * S * area2).ravel())
    if not X:
        return np.zeros(0), np.zeros(0), np.zeros(0)
    return np.concatenate(X), np.concatenate(Y), np.concatenate(Wt)


def dbl(fun, A, B, rho, q):
    """int fun d(kappa^r * kappa^r), q = rho - r; fun(xi, eta) -> [p, a, b]"""
    d0 = A.c - B.c
    tot = 0
    for (s1, x10, x11, e10, e11) in pieces(q):
        for (s2, x20, x21, e20, e21) in pieces(q):
            # xi = x10+x20 + x11 t1 + x21 t2 ; eta likewise
            xa, xb, xc = x11, x21, x10 + x20
            ea, eb, ec = e11, e21, e10 + e20
            sq = [(0.0, 0.0), (q, 0.0), (q, q), (0.0, q)]
            sq = clip(sq, xa, xb, A.c - xc)            # xi <= cA
            if len(sq) >= 3:
                sq = clip(sq, ea, eb, B.c - ec)        # eta <= cB
            if len(sq) < 3:
                continue
            for sgn in (+1, -1):                        # two sides of the kink line xi - eta = d0
                pg = clip(sq, sgn * (xa - ea), sgn * (xb - eb), sgn * (d0 - (xc - ec)))
                if len(pg) < 3:
                    continue
                t1, t2, w = tri_nodes(pg)
                if len(w) == 0:
                    continue
                xi = xc + xa * t1 + xb * t2
                eta = ec + ea * t1 + eb * t2
                tot = tot + s1 * s2 / rho ** 2 * np.einsum('p,pab->ab', w, fun(xi, eta))
    return tot


def sgl(fun, A, B, rho):
    """int fun d kappa (r = 0)"""
    d0 = A.c - B.c
    t, w = gl01(NT)
    tot = 0
    for (s1, x0, x1, e0, e1) in pieces(rho):
        br = {0.0, rho}
        for (aa, bb) in ((x1 - e1, d0 - (x0 - e0)), (x1, A.c - x0), (e1, B.c - e0)):   # aa*tau = bb
            if aa != 0 and 0 < bb / aa < rho:
                br.add(bb / aa)
        br = sorted(br)
        for lo, hi in zip(br[:-1], br[1:]):
            tau = lo + (hi - lo) * t
            tot = tot + s1 / rho * np.einsum('p,pab->ab', (hi - lo) * w, fun(x0 + x1 * tau, e0 + e1 * tau))
    return tot


def forms(A, B, k, rho):
    """G0, G1, G2 for the pair (A, B)"""
    g0 = G0(A, B, k)
    ph = lambda xi, eta: Phi(A, B, k, xi, eta)
    g1 = k * sgl(ph, A, B, rho)
    d0 = abs(A.c - B.c)
    part1 = dbl(ph, A, B, rho, rho)
    # r-integral, split where the clipped geometry changes (q = rho - r in {d0/2, d0, c/2, c})
    br = {0.0, rho}
    for qq in (d0 / 2, d0, A.c / 2, A.c, B.c / 2, B.c):
        if 0 < rho - qq < rho:
            br.add(rho - qq)
    br = sorted(br)
    t, w = gl01(NR)
    part2 = 0
    for lo, hi in zip(br[:-1], br[1:]):
        for tt, ww in zip(t, w):
            r = lo + (hi - lo) * tt
            part2 = part2 + (hi - lo) * ww * dbl(lambda xi, eta: Psi(A, B, k, xi, eta, r), A, B, rho, rho - r)
    g2 = k * k * part1 + k * part2
    return g0, g1, g2


# ---- optimisation --------------------------------------------------------------------------------------------
K0 = np.zeros((4, 4)); K0[0, 1] = K0[1, 0] = 1.0; K0[1, 1] = -1.0
KR = np.zeros((4, 4)); KR[0, 3] = KR[3, 0] = 1.0; KR[1, 2] = KR[2, 1] = -1.0      # F*LU - U*LF = 0


def best_P(Gam):
    """min tr(P Gam) over P >= 0, P >= K0 + tau*KR; returns cost, P, tau"""
    ev, Q = np.linalg.eigh(Gam)
    ev = np.clip(ev, 1e-14 * ev.max(), None)
    Gh = Q @ np.diag(np.sqrt(ev)) @ Q.T
    Gih = Q @ np.diag(1 / np.sqrt(ev)) @ Q.T

    def cost(tau):
        e = np.linalg.eigvalsh(Gh @ (K0 + tau * KR) @ Gh)
        return e[e > 0].sum()
    lo, hi = -50.0, 50.0
    gr = (np.sqrt(5) - 1) / 2
    a, b = hi - gr * (hi - lo), lo + gr * (hi - lo)
    fa, fb = cost(a), cost(b)
    for _ in range(200):
        if fa < fb:
            hi, b, fb = b, a, fa; a = hi - gr * (hi - lo); fa = cost(a)
        else:
            lo, a, fa = a, b, fb; b = lo + gr * (hi - lo); fb = cost(b)
    tau = (lo + hi) / 2
    e, V = np.linalg.eigh(Gh @ (K0 + tau * KR) @ Gh)
    Pp = V @ np.diag(np.clip(e, 0, None)) @ V.T
    P = Gih @ Pp @ Gih
    return cost(tau), P, tau


def solve(k, cF, cU, rho, nF, nU, verbose=False):
    import scipy.linalg as sl
    F = Basis(cF, nF, k); U = Basis(cU, nU, k)
    FF = forms(F, F, k, rho); FU = forms(F, U, k, rho); UU = forms(U, U, k, rho)
    JFU = Jform(F, U, k); JUU = Jform(U, U, k)
    n = nF + nU
    A = np.zeros((n, n)); A[:nF, nF:] = JFU; A[nF:, :nF] = JFU.T; A[nF:, nF:] = -JUU

    def Bmat(P):
        B = np.zeros((n, n))
        B[:nF, :nF] = P[0, 0] * FF[0] + P[0, 2] * (FF[1] + FF[1].T) + P[2, 2] * FF[2]
        B[nF:, nF:] = P[1, 1] * UU[0] + P[1, 3] * (UU[1] + UU[1].T) + P[3, 3] * UU[2]
        B[:nF, nF:] = P[0, 1] * FU[0] + P[0, 3] * FU[1] + P[1, 2] * FU[1] + P[2, 3] * FU[2]
        B[nF:, :nF] = B[:nF, nF:].T
        return (B + B.T) / 2

    def Gamma(x):
        f, u = x[:nF], x[nF:]
        q = lambda M, a, b: a @ M @ b
        G = np.zeros((4, 4))
        G[0, 0] = q(FF[0], f, f); G[1, 1] = q(UU[0], u, u); G[0, 1] = q(FU[0], f, u)
        G[0, 2] = q(FF[1], f, f); G[1, 3] = q(UU[1], u, u); G[0, 3] = q(FU[1], f, u); G[1, 2] = q(FU[1], f, u)
        G[2, 2] = q(FF[2], f, f); G[3, 3] = q(UU[2], u, u); G[2, 3] = q(FU[2], f, u)
        return G + np.triu(G, 1).T

    # baseline: D = F^2 (standard signed minorant with a common U)
    P0 = np.zeros((4, 4)); P0[0, 0] = 1.0
    B0 = Bmat(P0)[:nF, :nF]
    Kb = JFU @ np.linalg.solve(JUU, JFU.T)
    e0, V0 = sl.eigh((Kb + Kb.T) / 2, B0)
    M0 = e0[-1]
    f0 = V0[:, -1]; u0 = np.linalg.solve(JUU, JFU.T @ f0)
    x = np.concatenate([f0, u0])
    # joint optimisation over the trial x = (f, u) and tau; for each (x, tau) the optimal D is explicit:
    # cost = sum of positive eigenvalues of K_tau Gamma(x)   (quasi-Newton + Nelder-Mead, several starts).
    from scipy.optimize import minimize
    Bn = Bmat(P0 + np.diag([0, 1.0, 0, 0]))

    def value(xx, tau_, const_only=False):
        Gam = Gamma(xx)
        if const_only:                      # D a quadratic form in (F, U) only: the constant-multiplier class
            Gam = Gam[:2, :2]; Km = K0[:2, :2]
        else:
            Km = K0 + tau_ * KR
        ev = np.linalg.eigvalsh(Gam)
        if ev[0] <= 1e-13 * ev[-1]:
            Gam = Gam + (1e-13 * ev[-1] - min(ev[0], 0)) * np.eye(len(Gam))
        Lc = np.linalg.cholesky(Gam)
        e = np.linalg.eigvalsh(Lc.T @ Km @ Lc)
        return (xx @ A @ xx) / e[e > 0].sum()

    def optimise(const_only, starts):
        bestv, bestz = -np.inf, None
        for z0 in starts:
            fun = lambda z: -value(z[:-1] / np.sqrt(z[:-1] @ Bn @ z[:-1]), z[-1], const_only)
            z = z0.copy()
            cur = -fun(z)
            for rep in range(8):
                res = minimize(fun, z, method='BFGS', options=dict(gtol=1e-12, maxiter=3000))
                res2 = minimize(fun, res.x if res.fun < -cur else z, method='Nelder-Mead',
                                options=dict(xatol=1e-11, fatol=1e-15, maxiter=40000, adaptive=True))
                new = max(-res.fun, -res2.fun)
                if new > cur:
                    z = res.x if -res.fun >= -res2.fun else res2.x
                if new < cur + 1e-11:
                    break
                cur = new
            cur = -fun(z)
            if verbose:
                print(f"   {'const' if const_only else 'probe'} start: value {cur:.9f}", flush=True)
            if cur > bestv:
                bestv, bestz = cur, z
        bestz[:-1] /= np.sqrt(bestz[:-1] @ Bn @ bestz[:-1])
        return bestv, bestz
    rng = np.random.default_rng(1)
    x = x / np.sqrt(x @ Bn @ x)
    starts = [np.concatenate([x, [0.0]])] + [np.concatenate([x + 0.05 * rng.standard_normal(n), [0.0]]) for _ in range(2)]
    M0c, zc = optimise(True, starts)
    starts = [np.concatenate([zc[:-1], [t0]]) for t0 in (0.0, 0.02, -0.02)] + [np.concatenate([x, [0.01]])]
    M1v, z = optimise(False, starts)
    x, tau = z[:-1], z[-1]
    Gam = Gamma(x)
    e, V = np.linalg.eigh(Gam); Gh = V @ np.diag(np.sqrt(np.clip(e, 0, None))) @ V.T; Gih = np.linalg.pinv(Gh)
    e2, V2 = np.linalg.eigh(Gh @ (K0 + tau * KR) @ Gh)
    P = Gih @ (V2 @ np.diag(np.clip(e2, 0, None)) @ V2.T) @ Gih
    final = (x @ A @ x) / np.trace(P @ Gam)
    mineig = (np.linalg.eigvalsh(P).min(), np.linalg.eigvalsh(P - K0 - tau * KR).min())
    return dict(M0=M0, M0c=M0c, M1=final, tau=tau, P=P, Gam=Gam / Gam[0, 0], mineig=mineig, x=x)


if __name__ == "__main__":
    k = int(sys.argv[1]); eps = float(sys.argv[2]); rho = float(sys.argv[3]); n = int(sys.argv[4])
    r = solve(k, 1 + eps, 1 - eps, rho, n, n, verbose=len(sys.argv) > 5)
    print(f"k={k} cF={1+eps:.4f} cU={1-eps:.4f} rho={rho} n={n}: M0(D=F^2)={r['M0']:.8f} M0c(const V)={r['M0c']:.8f} M1(probe)={r['M1']:.8f} "
          f"gain_vs_const={1e6*(r['M1']/r['M0c']-1):.1f} ppm  tau={r['tau']:.5f} mineig(P,P-K)={r['mineig'][0]:.1e},{r['mineig'][1]:.1e}", flush=True)
