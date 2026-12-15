"""Check of the multi-site assembly of the probe kernels on actual integers, k = 2 (positions n, n+2).

n runs over n = 11 mod 30 and all d are prime to 30 (W-trick, B0 = (8/30) log x).
S(n) = sum_{d1|n, d2|n+2} mu(d1) mu(d2) F2(t1+t2),  F2(T) = int_T^c (y-T) f(y) dy  (the Maynard lambda for a
y-function f(t1+t2)),  f = ((c-y)/c)^m;   L_i(n) = sum_{d|n+h_i} mu(d)(1 - log d/(rho log x))_+ .
Predictions for the RATIOS to mean[S_a S_b] (the singular-series constant cancels):
   mean[S_a S_b L_1]/mean[S_a S_b]      -> sgl / G0          (one probe)
   mean[S_a S_b L_1 L_2]/mean[S_a S_b]  -> dbl / G0          (probes at two different positions: kappa*kappa)
   mean[S_a S_b L_1^2]/mean[S_a S_b]    -> (dbl + int_r) / G0 (two probes at the same position)
with k = 2 weights.  Finite-x corrections are O(1/log x) and are large; look at the trend.
Usage: probe_validate_k2.py c rho N x1,x2,...
"""
import sys
import numpy as np
import onehit_probe as op
from probe_validate import mobius


def experiment(x, N, c, rho):
    lx = np.log(float(x))
    Dmax = int(float(x) ** max(c, rho)) + 1
    mu = mobius(Dmax)
    from math import gcd
    x = x - (x % 30) + 11                      # W-trick: n = x + 30 j, so that (n(n+2), 30) = 1
    sq = [d for d in range(1, Dmax + 1) if mu[d] != 0 and gcd(d, 30) == 1]
    def off_of(n0, q):                         # smallest j >= 0 with x + 30 j = n0 mod q
        return ((n0 - x) * pow(30, -1, q)) % q if q > 1 else 0
    logs = {d: np.log(d) / lx for d in sq}
    S = [np.zeros(N), np.zeros(N)]; L1 = np.zeros(N); L2 = np.zeros(N)
    for d in sq:
        t = logs[d]
        if t < rho:
            L1[off_of(0, d)::d] += mu[d] * (1 - t / rho)
            L2[off_of(-2, d)::d] += mu[d] * (1 - t / rho)
    for d1 in sq:
        t1 = logs[d1]
        if t1 >= c:
            break
        for d2 in sq:
            T = t1 + logs[d2]
            if T >= c:
                break
            if gcd(d1, d2) != 1:
                continue
            # n = 0 mod d1, n = -2 mod d2
            n0 = (d1 * ((-2 * pow(d1, -1, d2)) % d2)) % (d1 * d2) if d2 > 1 else 0
            q = d1 * d2
            off = off_of(n0, q)
            V = (c - T) / c
            for a, m in enumerate((1, 2)):
                S[a][off::q] += int(mu[d1]) * int(mu[d2]) * c * c * V ** (m + 2) / ((m + 1) * (m + 2))
    out = {}
    for a in range(2):
        for b in range(a, 2):
            base = np.mean(S[a] * S[b])
            out[(a, b)] = (lx * lx * base * (8 / 30) ** 2, np.mean(S[a] * S[b] * L1) / base, np.mean(S[a] * S[b] * L1 * L2) / base,
                           np.mean(S[a] * S[b] * L1 * L1) / base)
    return out


if __name__ == "__main__":
    c = float(sys.argv[1]); rho = float(sys.argv[2]); N = int(sys.argv[3]); xs = [int(float(v)) for v in sys.argv[4].split(',')]
    k = 2
    B = op.Basis(c, 2, k); B.T = np.eye(2)
    g0 = op.G0(B, B, k)
    ph = lambda xi, eta: op.Phi(B, B, k, xi, eta)
    s1 = op.sgl(ph, B, B, rho)
    d1 = op.dbl(ph, B, B, rho, rho)
    t, w = op.gl01(op.NR)
    p2 = sum(rho * ww * op.dbl(lambda xi, eta: op.Psi(B, B, k, xi, eta, rho * tt), B, B, rho, rho - rho * tt) for tt, ww in zip(t, w))
    print(f"k=2 c={c} rho={rho} N={N}")
    print("prediction (a,b): G0 | one probe | two positions | same position (and same position without the derivative term)")
    for a in range(2):
        for b in range(a, 2):
            print(f"  ({a},{b}): {g0[a,b]:.5e} | {s1[a,b]/g0[a,b]:.4f} | {d1[a,b]/g0[a,b]:.4f} | {(d1[a,b]+p2[a,b])/g0[a,b]:.4f} ({d1[a,b]/g0[a,b]:.4f})")
    for x in xs:
        r = experiment(x, N, c, rho)
        print(f"x={x:.1e} (1/log x = {1/np.log(float(x)):.4f})")
        for key, v in r.items():
            print(f"  {key}: log^2x*mean={v[0]:.5e} (/G0 = {v[0]/g0[key]:.4f}) | {v[1]:.4f} | {v[2]:.4f} | {v[3]:.4f}", flush=True)
