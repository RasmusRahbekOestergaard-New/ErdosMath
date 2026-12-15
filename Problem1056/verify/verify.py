"""Plain-Python check of a prime with many equal factorials mod p.

Usage: python3 verify.py p            # largest multiplicity of a residue among 1!..(p-1)! mod p
       python3 verify.py p value      # list the m with m! = value (mod p)
Slow (about 1-2 minutes per 10^8 steps) but has no dependencies.
Examples: verify.py 34614961 33919633  (a(15), 16 values)
          verify.py 169916011 140320727 (a(16), 17 values)
"""
import sys

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

p = int(sys.argv[1])
print("prime:", is_prime(p))
f = 1
if len(sys.argv) > 2:
    t = int(sys.argv[2]); ms = []
    for m in range(1, p):
        f = f * m % p
        if f == t: ms.append(m)
    print(len(ms), ms)
else:
    cnt = bytearray(p); best = 0; arg = 0
    for m in range(1, p):
        f = f * m % p
        c = cnt[f] + 1; cnt[f] = c
        if c > best: best, arg = c, f
    print("max count", best, "value", arg)
