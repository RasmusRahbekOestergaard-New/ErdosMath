"""Monte Carlo check (independent of the Laplace-inversion machinery) of the four integrals of cert_pfu at k sites:
  |F|^2 = int prod g(x_i)^2 d(x_i) [sum_a F_a(s) mean_i phi_a(x_i)]^2,
  erased terms from (virtual:erase) of the manuscript with k in place of 35.
Usage: mc_pfu.py data.tex k prices.json nsamples seed"""
import sys, re, json
import numpy as np
D, k, pj, N, seed = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(float(sys.argv[4])), int(sys.argv[5])
Y = 0.2866; NSH = 3477; h = Y / NSH; CAP = 0.14825
CG = 23.680632001327476; BG = 12.950966720631120
def g(t): return CG * np.exp(-BG * t / 2) * (0.982 / (1 + 164 * t / Y) + 0.018 / (1 + 0.1 * t / Y))
def dcap(t): return 1 - np.log(np.maximum(1.0, t / CAP))
def phi(t):
    x = 2 * t / (t + 0.01) - 1
    return [np.ones_like(x), x, (3 * x * x - 1) / 2, (5 * x ** 3 - 3 * x) / 2]
def prof(tag):
    rows = []
    for line in open(D):
        m = re.match(r"^%s(\d{3})\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s*$" % tag, line)
        if m: rows.append([int(x) for x in m.groups()])
    rows.sort()
    kn = np.array([r[1] for r in rows]) * 1e-15
    return kn, [np.array([r[2 + a] for r in rows]) * 1e-15 for a in range(4)]
knF, F = prof('F'); knU, U = prof('U')
def ev(kn, vals, a, s):
    return np.interp(s, kn, vals[a], left=0.0, right=0.0)
pr = json.load(open(pj))
qsh = np.array(pr['qhat'][1:NSH + 1], dtype=float) * 1e-13
ph = np.array(pr['phat'][1:3190], dtype=float) * 1e-15
pinv = np.concatenate([1.0 / ph, np.zeros(NSH - 3189)])
# one-site sampler from f = g^2 d on [0, Y]
M = 1 << 21
xg = np.linspace(0, Y, M + 1)
fg = g(xg) ** 2 * dcap(xg)
cdf = np.concatenate([[0.0], np.cumsum((fg[1:] + fg[:-1]) / 2 * (Y / M))])
A00 = cdf[-1]; cdf /= A00
print("A00(0) =", A00)
# tables H_ai(z) = int_0^Y H_a(z+y) v_i(y) dy on a grid of step dz, by correlation (trapezoid)
dz = 1e-6; n = int(round(Y / dz))
sg = np.arange(n + 1) * dz
vy = g(sg) * dcap(sg); phy = phi(sg)
wtr = np.full(n + 1, dz); wtr[0] = wtr[-1] = dz / 2
from numpy.fft import rfft, irfft
L = 1 << 20
def corr(Hs, v):
    # out[j] = sum_m Hs[j+m] v[m]
    a = rfft(Hs, L); b = rfft(v, L)
    return irfft(a * np.conj(b), L)[:n + 1]
def erased_tables(kn, vals):
    Hs = [ev(kn, vals, a, sg) for a in range(4)]
    H00 = corr(Hs[0], vy * wtr)
    Haa = sum(corr(Hs[a], vy * phy[a] * wtr) for a in (1, 2, 3))
    Ha0 = [corr(Hs[a], vy * wtr) for a in (1, 2, 3)]
    return H00 + Haa / k, [x * (k - 1) / k for x in Ha0]
tF = erased_tables(knF, F); tU = erased_tables(knU, U)
rng = np.random.default_rng(seed)
B = 500000
acc = np.zeros(4); acc2 = np.zeros(4); tot = 0
while tot < N:
    u = rng.random((B, k))
    x = np.interp(u, cdf, xg)
    ph_ = phi(x)                                     # list of (B, k)
    # full
    s = x.sum(axis=1)
    val = np.zeros(B)
    for a in range(4):
        val += ev(knF, F, a, s) * ph_[a].mean(axis=1)
    t1 = A00 ** k * val * val
    # erased: retain the first k-1 coordinates
    z = x[:, :k - 1].sum(axis=1)
    ok = z < Y
    zi = np.clip(z / dz, 0, n - 1e-9); i0 = zi.astype(int); fr = zi - i0
    def tab(t):
        return np.where(ok, t[i0] * (1 - fr) + t[np.minimum(i0 + 1, n)] * fr, 0.0)
    eF = tab(tF[0]); eU = tab(tU[0])
    for a in (1, 2, 3):
        w = ph_[a][:, :k - 1].mean(axis=1)
        eF += w * tab(tF[1][a - 1]); eU += w * tab(tU[1][a - 1])
    sh = np.minimum(NSH - 1, (z / h).astype(int)); sh = np.where(ok, sh, 0)
    c = k * A00 ** (k - 1)
    t2 = 2 * c * eF * eU; t3 = c * qsh[sh] * eF * eF * ok; t4 = c * pinv[sh] * eU * eU * ok
    for j, t in enumerate((t1, t2, t3, t4)):
        acc[j] += t.sum(); acc2[j] += (t * t).sum()
    comb = t2 - t1 - t3 - t4
    if tot == 0: cs = 0.0; cs2 = 0.0
    cs += comb.sum(); cs2 += (comb * comb).sum()
    tot += B
names = ["|F|^2", "2<EF,EU>", "|sqrt q EF|^2", "|EU/sqrt p|^2"]
for j, nm in enumerate(names):
    m = acc[j] / tot; sd = np.sqrt((acc2[j] / tot - m * m) / tot)
    print(f"{nm:16s} = {m:.6f} +- {sd:.6f}")
m = cs / tot; sd = np.sqrt((cs2 / tot - m * m) / tot)
print(f"P - |F|^2 (same samples) = {m:.6f} +- {sd:.6f}   N = {tot}")
