from math import prod
from collections import Counter
exec(open('check59.py').read().split("def is_sq")[0])
MODS = [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
def qr(n, m): return any(x*x % m == n % m for x in range(m))
used = Counter(); worst = 0
for R in exact:
    M = prod(R); N = sum(M//r for r in R)
    for j, m in enumerate(MODS):
        if not qr(N+2*M, m) or not qr(N-2*M, m):
            used[m] += 1; worst = max(worst, j); break
    else:
        print("NOT KILLED", R)
print(used, "max index needed", worst)
