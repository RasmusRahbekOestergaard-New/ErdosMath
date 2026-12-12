"""Independent brute-force check of c_n and b_n on Z^2 for small n.

Follows the Lean definitions literally: a walk is a sequence of steps (coordinate, sign),
pos(j) is the sum of the first j steps, a SAW has pos injective on {0..n}, and a bridge
(direction x) is a SAW with 0 < pos(j).x <= pos(n).x for 1 <= j <= n.
Compares with counts_2d.txt produced by saw.c.
"""
import itertools, sys

STEPS = [(1, 0), (-1, 0), (0, 1), (0, -1)]

def counts(n):
    c = b = 0
    for w in itertools.product(STEPS, repeat=n):
        pos = [(0, 0)]
        for (dx, dy) in w:
            x, y = pos[-1]
            pos.append((x + dx, y + dy))
        if len(set(pos)) != n + 1:
            continue
        c += 1
        if all(0 < pos[j][0] <= pos[n][0] for j in range(1, n + 1)):
            b += 1
    return c, b

table = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else "counts_2d.txt"):
    n, cn, bn = map(int, line.split())
    table[n] = (cn, bn)
for n in range(1, 11):
    got = counts(n)
    assert got == table[n], (n, got, table[n])
    print(n, *got, "ok")
