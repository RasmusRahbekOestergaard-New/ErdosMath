"""Verify all four July 2026 conjectures by prime orbits and a common period."""
from math import isqrt, lcm

def prime_orbit(p):
    # For p odd prime, Fermat reduces the outer exponent modulo p-1.
    x = pow(2, 256, p)
    y = pow(2, 256, p-1)
    seen = {}
    hits = []
    while (x, y) not in seen:
        k = len(seen) + 8
        seen[x, y] = k
        if (x + 1) * pow(2, y, p) % p == 1:
            hits.append(k)
        x, y = x*x % p, y*y % (p-1)
    if seen[x, y] != 8:
        raise ArithmeticError("Unexpected preperiod")
    period = len(seen)
    return period, {k % period for k in hits}

table = {}
for p in range(3, 150, 2):
    if all(p % d for d in range(2, isqrt(p)+1)):
        period, residues = prime_orbit(p)
        if residues:
            table[p] = period, residues
            print(p, period, sorted(residues))

def least(k):
    return next((p for p, (period, residues) in table.items()
                 if k % period in residues), None)

period = lcm(55, *(m for m, _ in table.values()))
for n in range(period):
    expected = (101, 47, 101 if n%5 == 2 else 47 if n%55 == 18 else 149,
                47 if n%55 == 26 else 59)
    actual = (least(20*n+16), least(220*n+8), least(72*n+32), least(168*n+43))
    if actual != expected:
        raise ArithmeticError((n, actual, expected))
print("Verified all four formulas over a common period of", period)
