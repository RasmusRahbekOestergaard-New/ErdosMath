# Count sets R of k distinct primes with sum_{r in R} 1/r > 2.
import sys
from sympy import primerange
k = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
P = list(primerange(2, LIM))
inv = [1.0 / p for p in P]
# suffix "best": sum of the next j primes starting at index i
def best(i, j):
    return sum(inv[i:i + j])
count = 0
maxp = 0
def dfs(i, chosen, s):
    global count, maxp
    need = k - chosen
    if need == 0:
        if s > 2 - 1e-12:
            count += 1
        return
    while i < len(P):
        if s + sum(inv[i:i + need]) <= 2 - 1e-12:
            return
        if need == 1:
            # all primes p with s + 1/p > 2 from index i: count directly
            j = i
            while j < len(P) and s + inv[j] > 2 - 1e-12:
                j += 1
            count += j - i
            if j > i: maxp = max(maxp, P[j - 1])
            return
        dfs(i + 1, chosen + 1, s + inv[i])
        i += 1
dfs(0, 0, 0.0)
print(k, count, "largest prime used:", maxp)
