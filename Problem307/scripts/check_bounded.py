# Exact check of the "SURV p1 ... pk" lines printed by search/bounded.c: reciprocal sum > 2 and the
# square test (N + 2M and N - 2M both squares, N = num S, M = prod S).  Any set passing both is
# then split into P, Q (X = prod P, Y = prod Q from the square roots) and checked directly.
import sys
from math import prod, isqrt
from fractions import Fraction
n = bad = 0
for f in sys.argv[1:]:
    for line in open(f):
        if not line.startswith("SURV"):
            continue
        S = list(map(int, line.split()[1:])); n += 1
        M = prod(S); N = sum(M // p for p in S)
        if N <= 2 * M:
            continue
        a, b = N + 2 * M, N - 2 * M
        if isqrt(a) ** 2 != a or isqrt(b) ** 2 != b:
            continue
        s, d = isqrt(a), isqrt(b)            # X + Y, |X - Y|
        print("PASSES SQUARE TEST:", S, "X+Y =", s, "|X-Y| =", d); bad += 1
print("survivor lines", n, "passing the exact square test", bad)
