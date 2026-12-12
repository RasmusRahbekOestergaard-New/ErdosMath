# Stage-A window for the open Case-2 bases.  With r in Q, P = subset of R, A = sum_P 1/p:
#   A (Sigma' - A) = 1 - rho,   rho = (prod Q')^2 / M' = A / r.
# If r > B then rho < rho0 = Sigma'/B, so A lies in (y-, x-) or (x+, y+), where x-, x+ are the
# roots of X(Sigma' - X) = 1 and y-, y+ those of X(Sigma' - X) = 1 - rho0.  The upper window is the
# complement of the lower one (y- + y+ = Sigma'), so it suffices to list every subset T of R with
# sum_T 1/p in (y-, x-) and test both P = T and P = R - T.
# Writes, per base: lo hi (window widened by MARGIN) and the 59 primes; prints hit estimates.
import sys
from fractions import Fraction
from mpmath import mp, mpf, sqrt, log10
mp.dps = 60
INP, B, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
MARGIN = mpf("1e-13")   # double rounding error of a 59-term sum is < 1.3e-14
lines = [l.split() for l in open(INP) if l.strip()]
est = []
with open(OUT, "w") as f:
    for parts in lines:
        R = list(map(int, parts))
        S = Fraction(0)
        for p in R: S += Fraction(1, p)
        Sg = mpf(S.numerator) / mpf(S.denominator)
        rho0 = Sg / B
        xm = (Sg - sqrt(Sg * Sg - 4)) / 2
        ym = (Sg - sqrt(Sg * Sg - 4 + 4 * rho0)) / 2
        lo, hi = ym - MARGIN, xm + MARGIN
        f.write("%d %s %s %s\n" % (len(R), mp.nstr(lo, 25), mp.nstr(hi, 25), " ".join(parts)))
        # rough count: 2^59 subsets, sum roughly normal(mean Sigma/2, var sum 1/(4p^2))
        var = sum(mpf(1) / (4 * p * p) for p in R); mu = Sg / 2
        pdf = mp.exp(-(xm - mu) ** 2 / (2 * var)) / sqrt(2 * mp.pi * var)
        est.append((float((hi - lo) * pdf * 2 ** 59), float(Sg - 2)))
est.sort()
print("bases", len(est), " est hits: median %.3g  90%% %.3g  max %.3g  total %.3g"
      % (est[len(est) // 2][0], est[int(.9 * len(est))][0], est[-1][0], sum(e[0] for e in est)))
print("smallest Sigma'-2: %.3g" % min(e[1] for e in est))
