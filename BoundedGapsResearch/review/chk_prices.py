"""Independent exact check of the Young-free prices: export the shares actually used by glazer_prices.run (by
exec'ing a patched copy of its source in memory; the original file is not modified), recompute D_r exactly from
comparison:prefix / comparison:telescope with rows S74..S81 removed, and test p_r <= 1/(1+D_r)."""
import sys, json, re
from fractions import Fraction as Fr
sys.path.insert(0, 'run/scripts')
src = open('run/scripts/glazer_prices.py').read()
src = src.replace("        Lp = [0] * 83\n", "        SH.append((jb, Qb, rho, wstar, list(w)))\n        Lp = [0] * 83\n")
assert "SH.append" in src
ns = {'SH': [], '__name__': 'gp'}
exec(compile(src, 'gp_patched', 'exec'), ns)
D = sys.argv[1]
recs, _ = ns['read_W'](D)
# gate: manuscript checksums
p, q, I = ns['run'](recs)
print("ms checksums:", min(p[1:]) == 22903243421763, max(q) == 4212462200511746, sum(p) == 3103179033958398815, sum(q) == 20868669072882575)
ns['SH'].clear()
phat, qhat, I = ns['run'](recs, drop_from=74, reopt=True)
SH = ns['SH']
com = json.load(open('../data/cert_prices_noyoung_reopt.json'))
print("prices equal committed json:", com['phat'] == [int(x) for x in phat], com['qhat'] == [int(x) for x in qhat])
assert len(SH) == 282
# constraints
ok = True; w73min = None; lams = set()
prevj = 3190; prevQ = 0
for (jb, Qb, rho, ws, w) in SH:
    ok &= ws > 0 and all(x >= 0 for x in w[1:]) and sum(w[1:]) + ws == 1 and all(x == 0 for x in w[74:]) and w[73] > 0
    ok &= jb > prevj and Qb > prevQ and rho > 0
    prevj, prevQ = jb, Qb
    w73min = w[73] if w73min is None else min(w73min, w[73]); lams.add(ws)
print("shares: nonneg, sum exactly one, w*>0, w73>0, rows 74..81 zero, ends/Q increasing, rho>0:", ok, " min w73 =", float(w73min), " last end", prevj, " distinct w*:", sorted(float(x) for x in lams))
# independent exact D_r
A_T = [int(x) for x in ns['A_THRESH']]
delta = [Fr(0)] + [Fr(a - 400000, 10**6) for a in A_T]
Al = [None] + [Fr(3300 * 625, 720) * (delta[l]**4 - delta[l-1]**4) for l in range(1, 82)]
def J(d):
    if d <= Fr(264, 10000):
        return (1230 - 1100 * d) * d * d
    return (1230 - 1100 * Fr(264, 10000)) * d * d * Fr(628, 617) * (Fr(1472, 10000) / (Fr(2, 10) - 2 * d))**2
Jl = [None] + [J(delta[l]) for l in range(1, 82)]
d = [Fr(x, 10**18) for x in ns['D18']]
h = Fr(2866, 10000) / 3477
# levels in ordinary units: P, S1..S81 (lower ends of bands), C1..C5, end
lev = [Fr(525858, 10**6)] + [Fr(-(-286600 * (6379 + i) // 3477), 10**6) for i in range(1, 82)] + [Fr(x, 10**6) for x in (532888, 534040, 535192, 537470, 541220)] + [Fr(1)]
from flint import arb, fmpq, ctx
ctx.prec = 300
def AR(x):
    return arb(fmpq(x.numerator, x.denominator))
Dr = [arb(0)] * 3190
for (jb, Qb, rho, ws, w) in SH:
    v = [None] * 83; v[74] = Fr(0)
    for l in range(73, 0, -1):
        v[l] = v[l + 1] + w[l] / Jl[l]
    c = [Fr(0)]
    for i in range(1, 74):
        c.append(c[-1] + Al[i] / v[i])
    V = [None]
    for i in range(1, 74):
        V.append(1 / (1 / c[i] + ws / d[0]))
    for i in range(74, 82):
        V.append(d[0] / ws)
    for l in range(6):
        V.append(d[l] / ws)
    # float versions suffice for assignment? no: exact assignment
    # shells r with (r + jb) h <= lev[i]  <=>  r <= floor(lev[i]/h) - jb
    RV = [None] + [AR(rho * V[i]) for i in range(1, 88)]
    cut = [max(0, min(3189, int(lev[i] / h) - jb)) for i in range(88)]
    for i in range(1, 88):
        for r in range(cut[i - 1] + 1, cut[i] + 1):
            Dr[r] += RV[i]
bad = 0; slack = []
for r in range(1, 3190):
    lhs = arb(int(phat[r])) / 10**15
    rhs = 1 / (1 + Dr[r])
    if not (phat[r] > 0 and lhs <= rhs):      # arb comparison: True only if certain
        bad += 1
    slack.append(float(rhs - lhs))
print("p_r <= 1/(1+D_r) on all 3189 inner shells:", bad == 0, " max slack", max(slack), " min slack", min(slack))
invp = [float(Fr(10**15, int(phat[r]))) for r in range(1, 3190)]
print("max 1/p:", max(invp), "at shell", 1 + invp.index(max(invp)), "; 1/p on 3180..3189:", [round(x, 3) for x in invp[3179:]])
print("first charged shell:", min(r for r in range(1, 3190) if phat[r] < 10**15))
