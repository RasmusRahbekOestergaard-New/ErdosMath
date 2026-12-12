# Simulate the Lean DFS: candidates = primes < 797, choose k = 59, track M = prod, N = num.
# Weak prune: remaining k picks from a sorted suffix with head p contribute at most k/p.
# Strong prune: exact sum of first k of suffix.
import sys
from math import isqrt
from sympy import primerange
L = list(primerange(2, 797))
mode = sys.argv[1]
SUF=[[sum(1/q for q in L[i:i+k]) for k in range(60)] for i in range(len(L)+1)]
nodes = 0; leaves = 0; fails = 0
sys.setrecursionlimit(10000)
def sq(n): return isqrt(n)**2 == n
def go(i, k, M, N):
    global nodes, leaves, fails
    nodes += 1
    if k == 0:
        leaves += 1
        if N >= 2*M and sq(N+2*M) and sq(N-2*M): fails += 1
        return
    if i == len(L): return
    p = L[i]
    if mode == "weak":
        if N*p + M*k < 2*M*p: return
    else:
        if N/M + SUF[i][k] < 2 - 1e-9: return
    go(i+1, k-1, M*p, N*p + M)
    go(i+1, k, M, N)
go(0, 59, 1, 0)
print(mode, "nodes", nodes, "leaves", leaves, "square-test survivors", fails)
