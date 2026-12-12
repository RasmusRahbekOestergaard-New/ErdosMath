# Independent check of the C filter (sixty.c, mode 3) against a direct Python computation of
# "r(N'+2M')+M' and r(N'-2M')+M' are squares mod m" for every modulus used.
# Half the cases use r built by CRT to pass all 18 stage-1 moduli (r need not be prime for
# this test), so both the reject and the accept paths are exercised.
import random, subprocess
from math import prod
from sympy import primerange
from sympy.ntheory.modular import crt
SM = [64, 27, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
S2 = list(primerange(67, 1000))
pool = list(primerange(2, 1700))
SQ = {m: {x * x % m for x in range(m)} for m in SM + S2}
def ok(n, m): return n % m in SQ[m]
def passes(M, N, r, mods):
    return all(ok(r * (N + 2 * M) + M, m) and ok(r * (N - 2 * M) + M, m) for m in mods)
random.seed(1)
cases = []
for t in range(4000):
    R = sorted(random.sample(pool[:150], 59)); M = prod(R); N = sum(M // p for p in R)
    if t % 2 == 0:
        r = random.randrange(R[-1] + 1, 10 ** 9)
    else:
        opts = [[x for x in range(m) if passes(M, N, x, [m])] for m in SM]
        if not all(opts): continue          # this R is killed for every r by one modulus
        # CRT over the first 12 moduli (product ~7.5e16), then step to pass the other 6,
        # keeping r < 2^63 (the C test mode reads a signed 64-bit integer)
        W = prod(SM[:12]); r0 = int(crt(SM[:12], [random.choice(o) for o in opts[:12]])[0]) + W
        r = next((r0 + k * W for k in range(110) if passes(M, N, r0 + k * W, SM)), r0)
        assert r < 2 ** 63
    cases.append((R, r, M, N))
inp = "".join(f"{r} {' '.join(map(str, R))}\n" for R, r, _, _ in cases)
out = subprocess.run(["./sixty", "3"], input=inp, capture_output=True, text=True).stdout.split("\n")
bad = n1 = n2 = 0
for (R, r, M, N), line in zip(cases, out):
    c1, c2 = map(int, line.split())
    p1 = passes(M, N, r, SM); p2 = p1 and passes(M, N, r, S2)
    n1 += p1; n2 += p2
    if (c1, c2) != (int(p1), int(p2)): bad += 1; print("MISMATCH", r, R)
print(f"{len(cases)} cases, {n1} pass stage 1, {n2} pass stage 2, mismatches: {bad}")
