"""Numerical check of the C5 slab lemma (README section 4):
    f_H(x) <= max(0, 1/50 - 3*eps/100) + B
for every induced C5 of a template. (1) adversarial search on all 31 induced C5's of the
Grotzsch graph, any weights; (2) random weights near every C5 face of every template in
../search/templates/all_le13.g6 (off-face weight <= 3/100)."""
import sys, itertools, numpy as np
sys.path.insert(0, '../search')
from template_opt import Template, parse_g6

GROTZSCH = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)] + \
           [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]

def induced_c5(T):
    A = T.A
    out = []
    for S in itertools.combinations(range(T.n), 5):
        sub = A[np.ix_(S, S)]
        if sub.sum() == 10 and (sub.sum(1) == 2).all():
            c = [0]
            while len(c) < 5:
                c.append(next(j for j in range(5) if sub[c[-1], j] and j not in c))
            if sub[c[0], c[-1]]:
                out.append([S[j] for j in c])
    return out

def gap(T, x, C):
    A = T.A
    out = [v for v in range(T.n) if v not in C]
    U = [v for v in out if A[v, C].sum() <= 1]
    eps = x[U].sum()
    B = sum(x[u] * x[v] for u in U for v in out if A[u, v])
    return T.f(x)[0] - (max(0.0, 0.02 - 0.03 * eps) + B)

rng = np.random.default_rng(5)
T = Template(11, GROTZSCH)
faces = induced_c5(T)
worst = -1
for C in faces:
    for trial in range(6):
        x = rng.dirichlet(np.ones(11) * rng.choice([0.3, 1, 3])); v = gap(T, x, C); s = 0.05
        for it in range(1500):
            y = np.clip(x + rng.normal(0, s, 11) * (rng.random(11) < 0.4), 0, None); y /= y.sum()
            w = gap(T, y, C)
            if w > v: x, v = y, w
            if it % 300 == 299: s *= 0.6
        worst = max(worst, v)
print(f'Grotzsch: {len(faces)} induced C5, adversarial max(f - bound) = {worst:.3g}', flush=True)

for g6 in open('../search/templates/all_le13.g6').read().split():
    n, E = parse_g6(g6)
    if n < 5: continue
    T = Template(n, E); worst = -1; faces = induced_c5(T)
    for C in faces:
        out = [v for v in range(n) if v not in C]
        for _ in range(60):
            x = np.zeros(n); x[C] = rng.dirichlet(np.ones(5) * rng.choice([0.5, 2, 20]))
            off = rng.dirichlet(np.ones(len(out)) * rng.choice([0.2, 1])) * 0.03 * rng.random()
            x[C] *= 1 - off.sum(); x[out] = off
            worst = max(worst, gap(T, x, C))
    print(f'{g6}: {n} vertices, {len(faces)} induced C5, max(f - bound) = {worst:.3g}', flush=True)
