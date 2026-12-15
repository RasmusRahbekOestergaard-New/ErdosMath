"""Heuristic expected number of primes <= X with at least j equal factorials mod p.

Model: for each prime p the residues 1!..(p-1)! behave like p random draws from p values,
so the number of residues hit exactly j times is about p*e^-1/j!. Summing over primes <= X
gives about X^2/(2 e j! ln X).
"""
import math
f = math.factorial
def expected(X, j):
    return X * X / (2 * math.e * f(j) * math.log(X)) * sum(f(j) / f(k) for k in range(j, j + 10))

for X in (1e7, 3.5e7, 1e8, 1.7e8, 7e8):
    print("%.2e" % X, " ".join("j=%d:%.2f" % (j, expected(X, j)) for j in (15, 16, 17, 18)))
