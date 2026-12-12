"""Exact (rational) check of a box-cell certificate produced by gsearch.py (README §8).

    python3 gverify.py TREE.jsonl

Replays the subdivision tree with fractions.Fraction boxes and re-checks every node:
  'E'          the slice K(B) = B ∩ {sum x = 1} is empty, or misses the D5 fundamental domain F
               (F = {u0 >= u1, u2, u3, u4 and u1 >= u4}; every weighting has an image in F);
  'S', j       split at the midpoint of coordinate j;
  'L', ...     the certificate holds on K(B), checked exactly;
  'F'          a gap (depth limit); counted and reported.
No floating point is used in any check. Certificates (statements in gbox2.py; LEMMA and
FOLD are the Lean theorems exists_half_le_strong and exists_half_fold): EASY = Lemma E,
LEMMA, FOLD, HALF (S, p) and ST (S, T) explicit halves.
"""
import sys, json, os, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gcert_core import (n, E, ADJ, FACES, lfold, nbr_count, all_leans, fold_maps, bad_edges)

HALF = Fr(1, 2)
ONE50 = Fr(1, 50)
CF = Fr(45, 160)


# ------------------------------------------------------------------ exact bounds on K

def tighten(lo, hi):
    lo, hi = list(lo), list(hi)
    for _ in range(2):
        s_lo, s_hi = sum(lo), sum(hi)
        if s_lo > 1 or s_hi < 1:
            return None
        lo = [max(l, 1 - (s_hi - h)) for l, h in zip(lo, hi)]
        hi = [min(h, 1 - (s_lo - l)) for l, h in zip(lo, hi)]
    if any(l > h for l, h in zip(lo, hi)):
        return None
    return lo, hi


def lin_min(a, lo, hi):
    """Exact min of a.x over K (greedy)."""
    R = 1 - sum(lo)
    val = sum(ai * li for ai, li in zip(a, lo))
    for k in sorted(range(n), key=lambda k: a[k]):
        if R <= 0:
            break
        take = min(hi[k] - lo[k], R)
        val += a[k] * take
        R -= take
    return val


def lin_max(a, lo, hi):
    return -lin_min([-v for v in a], lo, hi)


def center(lo, hi):
    cap = [h - l for l, h in zip(lo, hi)]
    R = 1 - sum(lo)
    tot = sum(cap)
    r = R / tot if tot > 0 else Fr(0)
    return [l + c * r for l, c in zip(lo, cap)]


def pmax(al, ah, bl, bh):
    return max(al * bl, al * bh, ah * bl, ah * bh)


def in_fundamental(lo, hi):
    if any(hi[0] < lo[j] for j in (1, 2, 3, 4)):
        return False
    if hi[1] < lo[4]:
        return False
    return True


# ------------------------------------------------------------------ certificates

class Lemma:
    """(F) rows and the factorisation g = sum_{u in U} x_u beta_u(x) (exact)."""
    def __init__(self, C, sigma):
        w = [Fr(0)] * n
        for v in range(n):
            if v in C:
                continue
            k = nbr_count(C, v)
            w[v] = Fr(3) if k == 0 else (Fr(1) if k == 1 else Fr(0))
        self.U = [v for v in range(n) if w[v] > 0]
        Lu = {u: [Fr(0)] * n for u in self.U}
        rows = []
        for i in range(5):
            f = lfold(C, sigma, i)
            m = lambda j: [Fr(1) if f[v] == j else Fr(0) for v in range(n)]
            P = [a + b for a, b in zip(m(i), m((i + 2) % 5))]
            t = [HALF - p for p in P]
            rows.append(t)
            for p in ((i + 3) % 5, (i + 4) % 5):
                rows.append([a - b for a, b in zip(m(p), t)])
                for a, b in bad_edges(f, {i, (i + 2) % 5, p}):
                    ua, ub = a in Lu, b in Lu
                    if not (ua or ub):
                        raise AssertionError('bad edge outside U')
                    if ua and ub:
                        Lu[a][b] += Fr(1, 20); Lu[b][a] += Fr(1, 20)
                    elif ua:
                        Lu[a][b] += Fr(1, 10)
                    else:
                        Lu[b][a] += Fr(1, 10)
        self.rows = rows
        self.beta = {u: [Fr(3) * w[u] / 100 + w[u] / 50 * w[v] - Lu[u][v] for v in range(n)]
                     for u in self.U}

    def ok(self, lo, hi):
        if any(lin_min(r, lo, hi) < 0 for r in self.rows):
            return False
        return all(hi[u] == 0 or lin_min(self.beta[u], lo, hi) >= 0 for u in self.U)


DELTA = Fr(427, 10000)
TIE = Fr(1, 10 ** 12)


def tie_weight(e3, e4):
    """Weight of envelope 3 (a convex combination of two valid over-estimators is valid);
    the same rule as gbox2, so that float screening and exact check pick the same bound."""
    if e3 < e4 - TIE:
        return Fr(1)
    if e4 < e3 - TIE:
        return Fr(0)
    return HALF


def edge_env(a, b, lo, hi, c):
    """McCormick over-estimator of x_a x_b (vector, const), the one smaller at c."""
    e3 = hi[a] * c[b] + lo[b] * c[a] - hi[a] * lo[b]
    e4 = lo[a] * c[b] + hi[b] * c[a] - lo[a] * hi[b]
    w3 = tie_weight(e3, e4)
    v = [Fr(0)] * n
    v[b] += w3 * hi[a] + (1 - w3) * lo[a]
    v[a] += w3 * lo[b] + (1 - w3) * hi[b]
    return v, -w3 * hi[a] * lo[b] - (1 - w3) * lo[a] * hi[b]


def easy_ok(I, lo, hi):
    """Lemma E: x(I) >= 1/2 - delta on K for the independent set I (bitmask)."""
    assert all(not (I >> a & 1 and I >> b & 1) for a, b in E)
    return lin_min([Fr(I >> v & 1) for v in range(n)], lo, hi) >= HALF - DELTA


class Fold:
    def __init__(self, f, i):
        self.P = [Fr(1) if f[v] in (i, (i + 2) % 5) else Fr(0) for v in range(n)]
        self.bad = bad_edges(f, set(range(5)))

    def ok(self, lo, hi):
        """G = 3/20 q - CF q^2 - Bad >= 0 on K, q = P.x - 2/5: chord for -q^2, McCormick
        over-estimators for the bad edges, then an exact linear minimum."""
        c = center(lo, hi)
        ql = lin_min(self.P, lo, hi) - Fr(2, 5)
        qh = lin_max(self.P, lo, hi) - Fr(2, 5)
        slope = Fr(3, 20) - CF * (ql + qh)
        vec = [slope * p for p in self.P]
        const = -Fr(2, 5) * slope + CF * ql * qh
        for a, b in self.bad:
            v, k = edge_env(a, b, lo, hi, c)
            vec = [x - y for x, y in zip(vec, v)]
            const -= k
        return lin_min(vec, lo, hi) + const >= 0


def half_ok(S, p, lo, hi):
    """y = x on S plus t = 1/2 - x(S) of class p: e(y) = e(S) + t x(N(p) ∩ S) <= 1/50 on K."""
    assert not S >> p & 1
    bS = [Fr(S >> v & 1) for v in range(n)]
    bD = [Fr(1) if (S >> v & 1 and ADJ[p][v]) else Fr(0) for v in range(n)]
    if lin_max(bS, lo, hi) > HALF:                                     # t >= 0
        return False
    if lin_min([b + (1 if v == p else 0) for v, b in enumerate(bS)], lo, hi) < HALF:   # t <= x_p
        return False
    c = center(lo, hi)
    vec = [Fr(0)] * n; const = Fr(0)
    for a, b in E:
        if S >> a & 1 and S >> b & 1:
            v, k = edge_env(a, b, lo, hi, c)
            vec = [x + y for x, y in zip(vec, v)]; const += k
    tl = HALF - lin_max(bS, lo, hi); th = HALF - lin_min(bS, lo, hi)
    dl = lin_min(bD, lo, hi); dh = lin_max(bD, lo, hi)
    tc = HALF - sum(b * x for b, x in zip(bS, c)); dc = sum(b * x for b, x in zip(bD, c))
    ta = [-b for b in bS]                       # t = 1/2 + ta.x on K
    w3 = tie_weight(th * dc + dl * tc - th * dl, tl * dc + dh * tc - tl * dh)
    vec = [x + w3 * (th * d + dl * a) + (1 - w3) * (tl * d + dh * a) for x, d, a in zip(vec, bD, ta)]
    const += w3 * (dl * HALF - th * dl) + (1 - w3) * (dh * HALF - tl * dh)
    return lin_max(vec, lo, hi) + const <= ONE50


def st_ok(S, T, lo, hi, mu_float):
    """Half y = x on S, mu x on T, mu = (1/2 - x(S))/x(T). e(y) is convex in mu, so
    e(y) <= max(Phi_Mlo(x), Phi_Mhi(x)); each Phi is bounded with McCormick envelopes."""
    assert not S & T and T
    bS = [Fr(S >> v & 1) for v in range(n)]
    bT = [Fr(T >> v & 1) for v in range(n)]
    if lin_max(bS, lo, hi) > HALF:
        return False
    if lin_min([a + b for a, b in zip(bS, bT)], lo, hi) < HALF:
        return False
    if lin_min(bT, lo, hi) <= 0:
        return False
    D = 1 << 24
    Mlo = max(Fr(int(mu_float[0] * D) - 2, D), Fr(0))
    Mhi = min(Fr(int(mu_float[1] * D) + 2, D), Fr(1))
    row = lambda M: [HALF - a - M * b for a, b in zip(bS, bT)]
    if Mhi < 1 and lin_max(row(Mhi), lo, hi) > 0:
        return False
    if Mlo > 0 and lin_min(row(Mlo), lo, hi) < 0:
        return False
    c = center(lo, hi)
    for M in (Mlo, Mhi):
        vec = [Fr(0)] * n; const = Fr(0)
        for a, b in E:
            sa, sb, ta, tb = S >> a & 1, S >> b & 1, T >> a & 1, T >> b & 1
            k = Fr(1) if (sa and sb) else (M if ((sa and tb) or (ta and sb)) else (M * M if (ta and tb) else Fr(0)))
            if k:
                v, kk = edge_env(a, b, lo, hi, c)
                vec = [x + k * y for x, y in zip(vec, v)]; const += k * kk
        if lin_max(vec, lo, hi) + const > ONE50:
            return False
    return True


# ------------------------------------------------------------------ replay

def MAXIND_CHECK(sets):
    return all(all(not (I >> a & 1 and I >> b & 1) for a, b in E) for I in sets)


def main(path):
    LEMMAS = [Lemma(C, sg) for C in FACES for sg in all_leans(C)]
    FOLDS = [Fold(f, i) for f in fold_maps() for i in range(5)]
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import numpy as np
    from gbox2 import mu_range as mu_range_float, MAXIND
    with open(path) as fh:
        nodes = [json.loads(line) for line in fh]
    stats = {}
    gaps = 0
    bad = []
    stack = [([Fr(0)] * n, [Fr(1)] * n)]
    pos = 0
    t0 = time.time()
    while stack:
        lo, hi = stack.pop()
        nd = nodes[pos]; pos += 1
        kind = nd[0]
        t = tighten(lo, hi)
        if kind == 'S':
            j = nd[1]
            m = (lo[j] + hi[j]) / 2
            h1 = list(hi); h1[j] = m
            l2 = list(lo); l2[j] = m
            stack.append((l2, hi))          # second child is popped after the first subtree
            stack.append((lo, h1))
            stats['S'] = stats.get('S', 0) + 1
            continue
        if kind == 'E':
            ok = t is None or not in_fundamental(*t)
        elif kind == 'F':
            gaps += 1
            ok = True
        else:
            if t is None:
                ok = True
            else:
                tl, th = t
                if nd[1] == 'easy':
                    ok = easy_ok(MAXIND[nd[2]], tl, th)
                elif nd[1] == 'half':
                    ok = half_ok(nd[2], nd[3], tl, th)
                elif nd[1] == 'lemma':
                    ok = LEMMAS[nd[2]].ok(tl, th)
                elif nd[1] == 'fold':
                    ok = FOLDS[nd[2]].ok(tl, th)
                else:
                    S, T = nd[2], nd[3]
                    fl = np.array([float(v) for v in tl]); fh_ = np.array([float(v) for v in th])
                    r = mu_range_float(S, T, fl, fh_)
                    ok = r is not None and st_ok(S, T, tl, th, r)
            kind = kind + ':' + nd[1] if kind == 'L' else kind
        stats[kind] = stats.get(kind, 0) + 1
        if not ok:
            bad.append((pos - 1, nd))
        if pos % 20000 == 0:
            print(f'  {pos}/{len(nodes)} nodes, {time.time() - t0:.0f}s, failures {len(bad)}', flush=True)
    assert pos == len(nodes), 'tree has trailing nodes'
    assert MAXIND_CHECK(MAXIND)
    print('nodes', len(nodes), stats)
    print('gaps (depth limit):', gaps)
    print('certificate failures:', len(bad), bad[:5])
    if not bad and gaps == 0:
        print('VERIFIED: f <= 1/50 on the whole simplex (exact arithmetic).')


if __name__ == '__main__':
    main(sys.argv[1])
