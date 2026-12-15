"""Independent check of the one-site probe kernels used in onehit_probe.py, on actual integers (k = 1).

For test functions f_a (vanishing at 0 and at c) put  S_a(n) = sum_{d|n} mu(d) Fbar_a(log d/log x),
Fbar_a(t) = int_t^c f_a,  and the probe  L(n) = sum_{d|n} mu(d) (1 - log d/(rho log x))_+ .
Predictions (x -> infinity), from notes/onehit_probe_derivation.md with k = 1:
   log x * mean[S_a S_b]       -> G0  = int f_a f_b
   log x * mean[S_a S_b L]     -> G1  = int Phi d kappa
   log x * mean[S_a S_b L^2]   -> G2  = int Phi d(kappa*kappa) + int_0^rho dr int Psi_r d(kappa^r*kappa^r)
The means are taken over a window of N consecutive integers starting at x; finite-x corrections are O(1/log x).
Usage: probe_validate.py c rho N x1,x2,...
"""
import sys
import numpy as np
import onehit_probe as op


def mobius(n):
    mu = np.ones(n + 1, dtype=np.int8); isp = np.ones(n + 1, dtype=bool)
    for p in range(2, n + 1):
        if isp[p]:
            isp[2 * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    return mu


def experiment(x, N, c, rho):
    lx = np.log(float(x))
    Dmax = int(float(x) ** max(c, rho)) + 1
    mu = mobius(Dmax)
    S = [np.zeros(N), np.zeros(N)]; Lp = np.zeros(N)
    for d in range(1, Dmax + 1):
        if mu[d] == 0:
            continue
        t = np.log(d) / lx
        off = (-x) % d
        if t < c:
            v = (c - t) / c
            # Fbar for f = t' * ((c-t')/c)^m, m = 1, 2:  int_t^c t' v^m dt' = c^2 [ v^{m+1}/(m+1) - v^{m+2}/(m+2) ]
            for a, m in enumerate((1, 2)):
                S[a][off::d] += mu[d] * c * c * (v ** (m + 1) / (m + 1) - v ** (m + 2) / (m + 2))
        if t < rho:
            Lp[off::d] += mu[d] * (1 - t / rho)
    out = {}
    for a in range(2):
        for b in range(a, 2):
            out[(a, b)] = (lx * np.mean(S[a] * S[b]), lx * np.mean(S[a] * S[b] * Lp), lx * np.mean(S[a] * S[b] * Lp * Lp))
    return out


if __name__ == "__main__":
    c = float(sys.argv[1]); rho = float(sys.argv[2]); N = int(sys.argv[3]); xs = [int(float(v)) for v in sys.argv[4].split(',')]
    B = op.Basis(c, 2, 1, e=1); B.T = np.eye(2)          # f_a = x * ((c-x)/c)^{a+1}, a = 0, 1
    g0, g1, g2 = op.forms(B, B, 1, rho)
    print(f"c={c} rho={rho} window N={N}")
    print("prediction   (a,b): G0, G1, G2")
    for a in range(2):
        for b in range(a, 2):
            print(f"  ({a},{b}): {g0[a,b]:.6e} {g1[a,b]:.6e} {g2[a,b]:.6e}   ratios G1/G0={g1[a,b]/g0[a,b]:.4f} G2/G0={g2[a,b]/g0[a,b]:.4f}")
    for x in xs:
        r = experiment(x, N, c, rho)
        print(f"x={x:.1e} (1/log x = {1/np.log(float(x)):.4f})")
        for key, v in r.items():
            print(f"  {key}: {v[0]:.6e} {v[1]:.6e} {v[2]:.6e}   ratios {v[1]/v[0]:.4f} {v[2]/v[0]:.4f}   measured/predicted: {v[0]/g0[key]:.4f} {v[1]/g1[key]:.4f} {v[2]/g2[key]:.4f}", flush=True)
