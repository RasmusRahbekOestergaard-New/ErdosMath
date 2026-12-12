"""Independent check of symmetric_certificate.json (exact rationals, no floats).

Replays the subdivision from the whole triangle: a cell listed in the certificate is checked with
its recorded half; any other cell must split by bisecting its longest edge exactly as certify.py does,
and both children are checked in turn. So the listed cells tile the triangle, and on each of them
the recorded half has at most 1/50 of the edges (degree-2 Bernstein coefficients of 1/50 - e(y) >= 0,
with y an affine function of the weights that satisfies 0 <= y <= x and sum y = 1/2 at the corners).
"""
from fractions import Fraction as Fr
import itertools, json, sys

E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)] + \
    [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]
f5 = Fr(1, 5)
V = [[f5] * 5 + [Fr(0)] * 6, [Fr(0)] * 5 + [f5] * 5 + [Fr(0)], [Fr(0)] * 10 + [Fr(1)]]

def x_of(lam):
    return [sum(l * v[i] for l, v in zip(lam, V)) for i in range(11)]

def half(piece, x):
    """Return y (the half's weight per class) for a recorded piece."""
    if len(piece) == 2:                       # S whole, rest from class p
        S, p = piece
        y = [x[i] if S >> i & 1 else Fr(0) for i in range(11)]
        y[p] = Fr(1, 2) - sum(y)
    else:                                     # S whole, p1 minus delta, rest from p2
        S, p1, p2, d = piece
        y = [x[i] if S >> i & 1 else Fr(0) for i in range(11)]
        s = Fr(1, 2) - sum(y) - x[p1]
        y[p1] = x[p1] - d
        y[p2] = s + d
    return y

def check(cell, piece):
    xs = [x_of(l) for l in cell]
    g = []
    for x in xs:
        y = half(piece, x)
        assert sum(y) == Fr(1, 2) and all(0 <= yi <= xi for yi, xi in zip(y, x)), 'infeasible'
        g.append(Fr(1, 50) - sum(y[u] * y[v] for u, v in E))
    assert min(g) >= 0, 'corner'
    for i, j in itertools.combinations(range(3), 2):
        m = x_of([(a + b) / 2 for a, b in zip(cell[i], cell[j])])
        y = half(piece, m)
        gm = Fr(1, 50) - sum(y[u] * y[v] for u, v in E)
        assert 2 * gm - (g[i] + g[j]) / 2 >= 0, 'bernstein'

data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'symmetric_certificate.json'))
assert not data['failed']
table = {}
for c in data['cells']:
    cell = tuple(tuple(Fr(v) for v in lam) for lam in c[:3])
    pc = c[3]
    table[cell] = (int(pc[0]), int(pc[1])) if len(pc) == 2 else (int(pc[0]), int(pc[1]), int(pc[2]), Fr(pc[3]))

used = 0
stack = [tuple(tuple(Fr(int(i == j)) for j in range(3)) for i in range(3))]
while stack:
    cell = stack.pop()
    if cell in table:
        check(cell, table[cell]); used += 1
        continue
    i, j = max(itertools.combinations(range(3), 2),
               key=lambda e: sum((a - b) ** 2 for a, b in zip(cell[e[0]], cell[e[1]])))
    assert max(abs(a - b) for a, b in zip(cell[i], cell[j])) > Fr(1, 2 ** 30), 'uncovered region'
    m = tuple((a + b) / 2 for a, b in zip(cell[i], cell[j]))
    c1 = list(cell); c1[i] = m
    c2 = list(cell); c2[j] = m
    stack += [tuple(c1), tuple(c2)]
assert used == len(table)
print(f'OK: {used} cells tile the triangle; each recorded half has at most 1/50 edges')
