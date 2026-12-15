"""From the committed term values (data/cert_q_k36_nu191.json): recombine Q with the orbit counts of probes:orbits,
check Cauchy-Schwarz consistency, and show what a k -> k+-1 slip in any single coefficient would do."""
import json
from fractions import Fraction as Fr
d = json.load(open('../data/cert_q_k36_nu191.json')); T = d['terms']; k = 36
H0 = Fr(28939, 10**6); L0 = Fr(-6519, 10**6); CONST = Fr(-9998, 10**6)
def Q(k1=k, kB=k, kCC=k, kE=k, kBB=k, kJC=k, kDD=k, k3=k, k4=k, ret=False):
    cs = float(CONST + k1 * L0 + Fr(k1 * (k1 - 1), 2) * H0 * H0)
    cM = {'1': cs, 'B': kB, 'CC': kCC * (kCC - 1) / 2}
    cN = {'E': kE, 'BB': kBB * (kBB - 1), 'JC': 2 * kJC * (kJC - 1), 'DD': kDD * (kDD - 1) / 2, 'BDCC': k3 * (k3 - 1) * (k3 - 2), 'C4': k4 * (k4 - 1) * (k4 - 2) * (k4 - 3) / 4}
    full = {t: 2 * cs * cM.get(t, 0) + cN.get(t, 0) for t in T}; full['1'] -= cs * cs
    M = lambda nm: sum(cM[t] * T[t][nm] for t in cM); N = lambda nm: sum(full[t] * T[t][nm] for t in T)
    q = 2 * M('FR') - 26 / 25 * N('FF') - 14 / 13 * N('RR')
    return (q, M, N) if ret else q
q, M, N = Q(ret=True)
print("recombined Q =", q, " json Qfin =", d['Qfin'])
FF, RR, FR = T['1']['FF'], T['1']['RR'], T['1']['FR']
print("|F|^2 =", FF, " |R|^2 =", RR, " <F,R> =", FR, "  check <F,R>^2 <= |F|^2|R|^2:", FR**2 <= FF * RR)
print("N(F,F) =", N('FF'), ">= M(F,F)^2/|F|^2 =", M('FF')**2 / FF, ";  N(R,R) =", N('RR'), ">= M(R,R)^2/|R|^2 =", M('RR')**2 / RR)
print("M(F,R)^2 =", M('FR')**2, "<= N(F,F)|R|^2 =", N('FF') * RR, "and <= N(R,R)|F|^2 =", N('RR') * FF)
print("upper bound for Q from Cauchy-Schwarz-free identity: Q <= |F|^2 always?  Q =", q, " |F|^2 =", FF)
for nm in ('k1', 'kB', 'kCC', 'kE', 'kBB', 'kJC', 'kDD', 'k3', 'k4'):
    print(f"  slip {nm}: k-1 -> Q = {Q(**{nm: k - 1}):+.5f}   k+1 -> Q = {Q(**{nm: k + 1}):+.5f}")
