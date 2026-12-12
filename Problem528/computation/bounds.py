"""Rigorous bounds on the square-lattice connective constant C_2 from exact counts.

Uses the two theorems proved in Lean (Erdos528/Basic.lean):
  connectiveConstant_le_root      C_k <= c_n^(1/n)   for every n >= 1
  root_b_le_connectiveConstant    b_n^(1/n) <= C_k   for every n >= 1
so each line of counts_2d.txt (n, c_n, b_n) gives  b_n^(1/n) <= C_2 <= c_n^(1/n).
The roots are rounded outwards (lower bound down, upper bound up) at 6 decimals.
"""
import sys
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING

getcontext().prec = 50

def root(x, n):
    return Decimal(x) ** (Decimal(1) / Decimal(n))

print("| n | c_n | b_n | lower b_n^(1/n) | upper c_n^(1/n) |")
print("|---|---|---|---|---|")
for line in open(sys.argv[1] if len(sys.argv) > 1 else "counts_2d.txt"):
    n, c, b = map(int, line.split())
    lo = root(b, n).quantize(Decimal("0.000001"), rounding=ROUND_FLOOR)
    hi = root(c, n).quantize(Decimal("0.000001"), rounding=ROUND_CEILING)
    print(f"| {n} | {c} | {b} | {lo} | {hi} |")
