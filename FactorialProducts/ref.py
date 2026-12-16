# independent check, plain Python: largest multiplicity of S(m) or H(m) mod p, m = 1..p-1
import sys
from collections import Counter
def count(mode, p):
    f = s = 1; c = Counter()
    for m in range(1, p):
        if mode == 1: f = f * m % p; s = s * f % p
        else: s = s * pow(m, m, p) % p
        c[s] += 1
    mx = max(c.values()); return mx, min(v for v, k in c.items() if k == mx)
for p in map(int, sys.argv[2:]):
    mx, v = count(int(sys.argv[1]), p); print(f"p={p} count={mx} value={v}")
