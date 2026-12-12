"""Certificates for the Grötzsch graph, general weights (README §8).

Every certificate is a statement "f(x) <= 1/50 for every x in a cell". It is valid when a
few homogeneous polynomial inequalities hold on the cell. Here x ranges over the 10-simplex
of weights on the 11 vertices, and s(x) = sum x = 1 is used to make every form homogeneous.

Three kinds of certificate, each resting on a theorem proved in Lean:

* LEMMA (C, sigma): the strengthened slab lemma `exists_half_le_strong` for the induced
  5-cycle C with leans sigma. It needs
      (F)  1/2 - P_i >= 0,  m_{i+3} - (1/2 - P_i) >= 0,  m_{i+4} - (1/2 - P_i) >= 0  (linear),
      g = 3/100 eps* s + eps*^2/50 - Bbar >= 0                                     (quadratic).
* FOLD (pi, i): the fold lemma `exists_half_fold` for the map pi : V -> Z5 and target i:
      edgeW <= max(0, 1/50 - 3/20 (P_i - 2/5)) + Bad_pi,
  so it needs  g1 = 3/20 (P_i - 2/5 s) s - Bad >= 0  and  g2 = s^2/50 - Bad >= 0.
* HALF (S, p): one explicit half, the classes S whole plus t = 1/2 - x(S) of class p. It
  needs t >= 0 and x_p - t >= 0 (linear), and g = s^2/50 - e(S) - t x(N(p) cap S) >= 0.

A homogeneous quadratic form g(x) = x^T Q x is >= 0 on the cell conv(v_0..v_k) if every
entry of V Q V^T is >= 0 (these are its degree-2 Bernstein coefficients). A linear form a.x
is >= 0 on the cell if it is >= 0 at every corner.

The vertex order is u_0..u_4 = 0..4 (outer cycle), w_0..w_4 = 5..9 (w_i ~ u_{i-1}, u_{i+1}),
z = 10 (adjacent to every w_i), as in `Erdos128/Grotzsch.lean`.
"""
import itertools
from fractions import Fraction as Fr
import numpy as np

n = 11
E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)] + \
    [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]
ADJ = [[False] * n for _ in range(n)]
for a, b in E:
    ADJ[a][b] = ADJ[b][a] = True


def cyc_adj(a, b):
    return (a - b) % 5 in (1, 4)


def induced_c5():
    """Every induced 5-cycle, as a list c with c[k] ~ c[k+1]."""
    out = []
    for S in itertools.combinations(range(n), 5):
        if sum(ADJ[a][b] for a in S for b in S) != 10:
            continue
        if any(sum(ADJ[a][b] for b in S) != 2 for a in S):
            continue
        c = [S[0]]
        while len(c) < 5:
            c.append(next(b for b in S if ADJ[c[-1]][b] and b not in c))
        out.append(c)
    return out


FACES = induced_c5()


def cand(S):
    """Positions k whose two cycle-neighbours contain S (as `cand` in Slab.lean)."""
    return [k for k in range(5) if all(cyc_adj(j, k) for j in S)]


def pos2(S, i, s):
    """Exactly `pos2` of StrongSlab.lean."""
    c = cand(S)
    if i in c and (i + 2) % 5 in c:
        return i if s else (i + 2) % 5
    for k in (i, i + 2, i + 1, i + 3, i + 4):
        if k % 5 in c:
            return k % 5
    raise ValueError


def lfold(C, sigma, i):
    """Exactly `lfold G c sigma i` of StrongSlab.lean, as a tuple indexed by vertex."""
    pos = {v: k for k, v in enumerate(C)}
    out = []
    for v in range(n):
        if v in pos:
            out.append(pos[v])
        else:
            S = [pos[u] for u in C if ADJ[v][u]]
            out.append(pos2(S, i, sigma[v]))
    return tuple(out)


def nbr_count(C, v):
    return sum(ADJ[v][u] for u in C)


# ---------------------------------------------------------------- forms (exact, Fraction)

def zero():
    return [[Fr(0)] * n for _ in range(n)]


def add_bilin(Q, a, b, c):
    """Q += c * sym(a b^T), i.e. the form gains c * (a.x)(b.x)."""
    for u in range(n):
        if a[u] == 0:
            continue
        for v in range(n):
            if b[v] == 0:
                continue
            Q[u][v] += c * a[u] * b[v] / 2
            Q[v][u] += c * a[u] * b[v] / 2


def add_edges(Q, edges, c):
    """Q += c * sum_{uv in edges} x_u x_v (each edge once)."""
    for a, b in edges:
        Q[a][b] += c / 2
        Q[b][a] += c / 2


ONES = [Fr(1)] * n


def ind(vs):
    return [Fr(1) if v in vs else Fr(0) for v in range(n)]


def mass_vec(f, j):
    return ind([v for v in range(n) if f[v] == j])


def bad_edges(f, used):
    return [(a, b) for a, b in E if not cyc_adj(f[a], f[b]) and f[a] in used and f[b] in used]


class Cert:
    """kind, data, linear rows (list of vectors), quadratic forms (list of matrices)."""
    def __init__(self, kind, data, lin, quad):
        self.kind, self.data, self.lin, self.quad = kind, data, lin, quad


def lemma_cert(C, sigma):
    others = [v for v in range(n) if v not in C]
    eps = [Fr(0)] * n
    for v in others:
        k = nbr_count(C, v)
        if k == 0:
            eps[v] = Fr(3)
        elif k == 1:
            eps[v] = Fr(1)
    Q = zero()
    add_bilin(Q, eps, ONES, Fr(3, 100))
    add_bilin(Q, eps, eps, Fr(1, 50))
    lin = []
    for i in range(5):
        f = lfold(C, sigma, i)
        P = [a + b for a, b in zip(mass_vec(f, i), mass_vec(f, (i + 2) % 5))]
        t = [Fr(1, 2) - p for p in P]        # 1/2 s - P_i
        lin.append(t)
        for p in ((i + 3) % 5, (i + 4) % 5):
            lin.append([m - tt for m, tt in zip(mass_vec(f, p), t)])
            add_edges(Q, bad_edges(f, {i, (i + 2) % 5, p}), Fr(-1, 10))
    return Cert('lemma', (tuple(C), tuple(sigma)), lin, [Q])


def fold_cert(f, i):
    P = [a + b for a, b in zip(mass_vec(f, i), mass_vec(f, (i + 2) % 5))]
    bad = bad_edges(f, set(range(5)))
    Q1 = zero()
    add_bilin(Q1, [p - Fr(2, 5) for p in P], ONES, Fr(3, 20))
    add_edges(Q1, bad, Fr(-1))
    Q2 = zero()
    add_bilin(Q2, ONES, ONES, Fr(1, 50))
    add_edges(Q2, bad, Fr(-1))
    return Cert('fold', (tuple(f), i), [], [Q1, Q2])


def half_cert(S, p):
    sv = ind(S)
    t = [Fr(1, 2) - a for a in sv]
    lin = [t, [Fr(1 if v == p else 0) - tt for v, tt in enumerate(t)]]
    Q = zero()
    add_bilin(Q, ONES, ONES, Fr(1, 50))
    add_edges(Q, [(a, b) for a, b in E if a in S and b in S], Fr(-1))
    nps = ind([u for u in S if ADJ[p][u]])
    add_bilin(Q, t, nps, Fr(-1))
    return Cert('half', (tuple(sorted(S)), p), lin, [Q])


def all_leans(C):
    others = [v for v in range(n) if v not in C and nbr_count(C, v) <= 1]
    for bits in itertools.product((True, False), repeat=len(others)):
        sg = [True] * n
        for v, b in zip(others, bits):
            sg[v] = b
        yield tuple(sg)


def fold_maps():
    """Maps that respect some induced C5 (README §6)."""
    maps = set()
    for C in FACES:
        pos = {v: k for k, v in enumerate(C)}
        opts = []
        for v in range(n):
            if v in pos:
                opts.append([pos[v]])
            else:
                opts.append(cand([pos[u] for u in C if ADJ[v][u]]))
        maps.update(itertools.product(*opts))
    return sorted(maps)


def build_certs():
    lem = [lemma_cert(C, sg) for C in FACES for sg in all_leans(C)]
    fold = [fold_cert(f, i) for f in fold_maps() for i in range(5)]
    half = [half_cert(S, p) for r in range(n + 1) for S in itertools.combinations(range(n), r)
            for p in range(n) if p not in S]
    return lem, fold, half


# ---------------------------------------------------------------- D5 symmetry

def d5():
    """The 10 automorphisms (rotations and reflections) as vertex permutations."""
    out = []
    for r in range(5):
        for refl in (False, True):
            g = []
            for v in range(n):
                if v == 10:
                    g.append(10)
                    continue
                k, base = v % 5, (v // 5) * 5
                k2 = (-k + r) % 5 if refl else (k + r) % 5
                g.append(base + k2)
            out.append(tuple(g))
    return out


AUT = d5()
for g in AUT:
    assert all(ADJ[g[a]][g[b]] for a, b in E)
