"""Exact check of a polytope-cell certificate tree produced by gsearch2.py (README §9).

    python3 gverify2.py TREE.jsonl [WORKERS]

A node's cell is K' = B ∩ {sum x = 1} ∩ {g_k . x <= c_k} (side constraints of gpoly.py: the 16
Lemma E hyperplanes x(I) <= 1/2 - delta and the D5 cuts u_j <= u_0, u_4 <= u_1). Every
inequality is checked in exact rational arithmetic:
  * min over K' of a.x is bounded below by the Lagrangian bound
        greedy_min(a + sum_k lam_k g_k) - sum_k lam_k c_k,   lam >= 0 rational,
    where greedy_min is the exact minimum over the box slice. The multipliers come from a
    floating-point LP and are then rounded to rationals; soundness only needs lam >= 0.
  * 'E' nodes: K' is empty, certified by Farkas multipliers lam >= 0 with
        greedy_min(sum lam_k g_k) > sum lam_k c_k.
'H' nodes add a cut x(S) <= 1/2 (first child) or x(S) >= 1/2 (second child) to the cell.
Leaf certificates: LEMMA (exists_half_le_strong), FOLD (exists_half_fold), HALF (S, p),
ST (S, T) and ORDER (pi: the greedy half along pi, a HALF on each piece), with the same
McCormick envelopes as the search (chosen at the same centre point).
"""
import sys, os, json, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gcert_core import n, E, ADJ, FACES, all_leans, fold_maps
from gverify import (tighten, lin_min, lin_max, Lemma, Fold, edge_env, tie_weight, HALF,
                     ONE50, CF, DELTA)
import gpoly
from gbox2 import MAXIND

# exact side constraints (same order as gpoly.SIDE_G)
SIDE = []
for I in MAXIND:
    SIDE.append(([Fr(I >> v & 1) for v in range(n)], HALF - DELTA))
for j in (1, 2, 3, 4):
    g = [Fr(0)] * n; g[j] = Fr(1); g[0] = Fr(-1); SIDE.append((g, Fr(0)))
g = [Fr(0)] * n; g[4] = Fr(1); g[1] = Fr(-1); SIDE.append((g, Fr(0)))
assert len(SIDE) == gpoly.NSIDE
for (g, c), gf, cf in zip(SIDE, gpoly.SIDE_G, gpoly.SIDE_C):
    assert [float(v) for v in g] == list(gf) and abs(float(c) - cf) < 1e-15

D = 1 << 40


def rat_lam(v):
    """Round a float multiplier to a nonnegative rational."""
    return Fr(max(int(round(float(v) * D)), 0), D)


def cut_rows(cuts):
    """Exact rows of the cuts [(mask, s)]: s = +1 is x(mask) <= 1/2, s = -1 is x(mask) >= 1/2."""
    return [([Fr(s * (m >> v & 1)) for v in range(n)], s * HALF) for m, s in cuts]


class ExactCell:
    def __init__(self, lo, hi, cuts=()):
        self.lo, self.hi = lo, hi
        self.flo = np.array([float(v) for v in lo]); self.fhi = np.array([float(v) for v in hi])
        self.rel = [k for k, (g, c) in enumerate(SIDE) if lin_max(g, lo, hi) > c]
        self.rows = [SIDE[k] for k in self.rel] + cut_rows(cuts)
        self.cuts = tuple(cuts)
        self.fcell = gpoly.Cell(self.flo, self.fhi)
        # same relevant set as the search (up to float/exact coincidences)
        self.fcell.G = np.array([[float(v) for v in g] for g, c in self.rows]).reshape(-1, n)
        self.fcell.C = np.array([float(c) for g, c in self.rows])
        self.fcell.rel = np.arange(len(self.rows))

    def lmin(self, a):
        """Exact lower bound of min over K' of a.x."""
        best = lin_min(a, self.lo, self.hi)
        if not self.rows:
            return best
        flam = self.fcell.lam_lp(np.array([float(v) for v in a]))
        # two roundings of the LP dual: dyadic (2^-40), and the nearest fraction with a small
        # denominator (the data have small denominators, so the exact optimum usually does too)
        for rnd in (rat_lam, lambda v: max(Fr(v).limit_denominator(1 << 16), Fr(0))):
            lam = [rnd(v) for v in flam]
            if not any(lam):
                continue
            b = list(a)
            cst = Fr(0)
            for l, (g, c) in zip(lam, self.rows):
                if l:
                    b = [x + l * y for x, y in zip(b, g)]
                    cst += l * c
            best = max(best, lin_min(b, self.lo, self.hi) - cst)
        return best

    def lmax(self, a):
        return -self.lmin([-v for v in a])

    def empty(self):
        """Farkas certificate that K' is empty."""
        if not self.rows:
            return False
        G = self.fcell.G; C = self.fcell.C
        Aeq = np.zeros((1, n + 1)); Aeq[0, :n] = 1
        c2 = np.zeros(n + 1); c2[-1] = 1
        A2 = np.hstack([G, -np.ones((len(G), 1))])
        res = linprog(c2, A_ub=A2, b_ub=C, A_eq=Aeq, b_eq=[1],
                      bounds=[(l, h) for l, h in zip(self.flo, self.fhi)] + [(None, None)], method='highs')
        if res.status != 0:
            return False
        flam = [-v for v in res.ineqlin.marginals]
        for rnd in (rat_lam, lambda v: max(Fr(v).limit_denominator(1 << 16), Fr(0))):
            lam = [rnd(v) for v in flam]
            if not any(lam):
                continue
            b = [Fr(0)] * n; cst = Fr(0)
            for l, (g, c) in zip(lam, self.rows):
                b = [x + l * y for x, y in zip(b, g)]; cst += l * c
            if lin_min(b, self.lo, self.hi) > cst:
                return True
        return False


def centre(cell):
    c = cell.fcell.empty_or_center()
    return [Fr(float(v)) for v in c] if c is not None else None


def lemma_ok(L, Lf, cell):
    rows = L.rows + [L.beta[u] for u in L.U if cell.hi[u] > 0]
    return all(cell.lmin(r) >= 0 for r in rows)


def fold_ok(F, cell, c):
    ql = cell.lmin(F.P) - Fr(2, 5)
    qh = cell.lmax(F.P) - Fr(2, 5)
    slope = Fr(3, 20) - CF * (ql + qh)
    vec = [slope * p for p in F.P]
    const = -Fr(2, 5) * slope + CF * ql * qh
    for a, b in F.bad:
        v, k = edge_env(a, b, cell.lo, cell.hi, c)
        vec = [x - y for x, y in zip(vec, v)]; const -= k
    return cell.lmin(vec) + const >= 0


def half_ok(S, p, cell, c):
    bS = [Fr(S >> v & 1) for v in range(n)]
    bD = [Fr(1) if (S >> v & 1 and ADJ[p][v]) else Fr(0) for v in range(n)]
    if cell.lmax(bS) > HALF:
        return False
    if cell.lmin([b + (1 if v == p else 0) for v, b in enumerate(bS)]) < HALF:
        return False
    vec = [Fr(0)] * n; const = Fr(0)
    for a, b in E:
        if S >> a & 1 and S >> b & 1:
            v, k = edge_env(a, b, cell.lo, cell.hi, c)
            vec = [x + y for x, y in zip(vec, v)]; const += k
    th = HALF - cell.lmin(bS); tl = HALF - cell.lmax(bS)
    dl = cell.lmin(bD); dh = cell.lmax(bD)
    tc = HALF - sum(b * x for b, x in zip(bS, c)); dc = sum(b * x for b, x in zip(bD, c))
    ta = [-b for b in bS]
    w3 = tie_weight(th * dc + dl * tc - th * dl, tl * dc + dh * tc - tl * dh)
    vec = [x + w3 * (th * d + dl * a) + (1 - w3) * (tl * d + dh * a) for x, d, a in zip(vec, bD, ta)]
    const += w3 * (dl * HALF - th * dl) + (1 - w3) * (dh * HALF - tl * dh)
    return cell.lmax(vec) + const <= ONE50


def st_ok(S, T, cell, c):
    bS = [Fr(S >> v & 1) for v in range(n)]
    bT = [Fr(T >> v & 1) for v in range(n)]
    if cell.lmax(bS) > HALF or cell.lmin([a + b for a, b in zip(bS, bT)]) < HALF or cell.lmin(bT) <= 0:
        return False
    r = gpoly.mu_range(S, T, cell.fcell)
    if r is None:
        return False
    DD = 1 << 24
    Mlo = max(Fr(int(r[0] * DD) - 2, DD), Fr(0))
    Mhi = min(Fr(int(r[1] * DD) + 2, DD), Fr(1))
    row = lambda M: [HALF - a - M * b for a, b in zip(bS, bT)]
    if Mhi < 1 and cell.lmax(row(Mhi)) > 0:
        return False
    if Mlo > 0 and cell.lmin(row(Mlo)) < 0:
        return False
    for M in (Mlo, Mhi):
        vec = [Fr(0)] * n; const = Fr(0)
        for a, b in E:
            sa, sb, ta, tb = S >> a & 1, S >> b & 1, T >> a & 1, T >> b & 1
            k = Fr(1) if (sa and sb) else (M if ((sa and tb) or (ta and sb)) else (M * M if (ta and tb) else Fr(0)))
            if k:
                v, kk = edge_env(a, b, cell.lo, cell.hi, c)
                vec = [x + k * y for x, y in zip(vec, v)]; const += k * kk
        if cell.lmax(vec) + const > ONE50:
            return False
    return True


LEMMAS = None
FOLDS = None


def init():
    global LEMMAS, FOLDS
    LEMMAS = [Lemma(C, sg) for C in FACES for sg in all_leans(C)]
    FOLDS = [Fold(f, i) for f in fold_maps() for i in range(5)]


def order_ok(perm, cell):
    """ORDER(perm): on the piece x(v_1..v_{k-1}) <= 1/2 <= x(v_1..v_k) of the cell, the half
    ({v_1..v_{k-1}}, v_k); the pieces cover the cell. Each piece is excluded by a linear bound,
    proved empty (Farkas), or certified by half_ok on the piece."""
    S = 0
    pre = [Fr(0)] * n
    for v in perm:
        nxt = list(pre); nxt[v] = Fr(1)
        if S and cell.lmin(pre) > HALF:
            return True                     # this and all later pieces are empty
        if cell.lmax(nxt) >= HALF:
            sub = ExactCell(cell.lo, cell.hi, cell.cuts + ((S, 1), (S | 1 << v, -1)))
            if not sub.empty():
                c = centre(sub)
                if c is None or not half_ok(S, v, sub, c):
                    return False
        pre = nxt; S |= 1 << v
    return True


def check_leaf(args):
    """(index, node, lo, hi, cuts) -> (index, ok)"""
    idx, nd, lo, hi, cuts = args
    lo = [Fr(v) for v in lo]; hi = [Fr(v) for v in hi]
    t = tighten(lo, hi)
    if t is None:
        return idx, nd[0] in ('E', 'L')
    cell = ExactCell(*t, cuts=cuts)
    if nd[0] == 'E':
        return idx, cell.empty()
    kind = nd[1]
    if kind == 'lemma':
        return idx, lemma_ok(LEMMAS[nd[2]], None, cell)
    if kind == 'order':
        return idx, order_ok(nd[2], cell)
    c = centre(cell)
    if c is None:
        return idx, cell.empty()
    if kind == 'fold':
        return idx, fold_ok(FOLDS[nd[2]], cell, c)
    if kind == 'half':
        return idx, half_ok(nd[2], nd[3], cell, c)
    if kind == 'st':
        return idx, st_ok(nd[2], nd[3], cell, c)
    return idx, False


def leaves(nodes):
    """Yield (index, node, lo, hi, cuts) for every leaf (boxes as exact dyadic strings).
    'S' nodes split a box coordinate; 'H' nodes cut along x(mask) = 1/2 (first child <=)."""
    stack = [([Fr(0)] * n, [Fr(1)] * n, ())]
    pos = 0
    while stack:
        lo, hi, cuts = stack.pop()
        nd = nodes[pos]; pos += 1
        if nd[0] == 'S':
            j = nd[1]
            m = Fr(float.fromhex(nd[2])) if len(nd) > 2 else (lo[j] + hi[j]) / 2
            h1 = list(hi); h1[j] = m
            l2 = list(lo); l2[j] = m
            stack.append((l2, hi, cuts)); stack.append((lo, h1, cuts))
            continue
        if nd[0] == 'H':
            stack.append((lo, hi, cuts + ((nd[1], -1),))); stack.append((lo, hi, cuts + ((nd[1], 1),)))
            continue
        yield pos - 1, nd, [str(v) for v in lo], [str(v) for v in hi], cuts
    assert pos == len(nodes), 'trailing nodes'


def main(path, workers):
    nodes = [json.loads(l) for l in open(path)]
    stats = {}
    jobs = []
    gaps = 0
    for idx, nd, lo, hi, cuts in leaves(nodes):
        key = nd[0] if nd[0] != 'L' else 'L:' + nd[1]
        stats[key] = stats.get(key, 0) + 1
        if nd[0] == 'F':
            gaps += 1
        else:
            jobs.append((idx, nd, lo, hi, cuts))
    print('nodes', len(nodes), stats, flush=True)
    t0 = time.time()
    bad = []
    with Pool(workers, initializer=init) as pool:
        for i, (idx, ok) in enumerate(pool.imap_unordered(check_leaf, jobs, chunksize=64)):
            if not ok:
                bad.append(idx)
            if (i + 1) % 20000 == 0:
                print(f'  {i + 1}/{len(jobs)} leaves, {time.time() - t0:.0f}s, failures {len(bad)}', flush=True)
    print('gaps (depth limit):', gaps)
    print('certificate failures:', len(bad), [nodes[i] for i in sorted(bad)[:5]])
    if not bad and gaps == 0:
        print('VERIFIED: f <= 1/50 on the whole simplex (exact arithmetic).')


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 4)
