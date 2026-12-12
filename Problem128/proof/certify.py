"""Exact (rational) certificate that max f_H <= 1/50 on a family of weightings.

The family is the image of a k-simplex under an affine map lam -> x(lam) = sum lam_i V_i
(the V_i are weight vectors with total 1). The simplex is subdivided; a cell is certified by
one explicit half (S, p): S whole classes plus part of class p, with
    t(x) = 1/2 - x(S),   q(x) = e(S) + t(x) * x(N(p) cap S).
The cell is certified when
  * the half is feasible at every corner (0 <= t <= x_p is linear in lam, so corners suffice),
  * every degree-2 Bernstein coefficient of g = 1/50 - q on the cell is >= 0 (then g >= 0).
All checks use fractions.Fraction, so the result has no rounding error. On a certified cell,
f_H(x) <= q(x) <= 1/50, and by the blow-up argument (README) every blow-up with those
proportions, of any order n, has a half with at most n^2/50 edges.
"""
from fractions import Fraction as Fr
import itertools, json, sys
import numpy as np

ONE50 = Fr(1, 50)


class Template:
    def __init__(self, n, E):
        self.n, self.E = n, E
        self.N = [set() for _ in range(n)]
        for u, v in E:
            self.N[u].add(v); self.N[v].add(u)
        # all pieces (S, p) with p not in S, as bitmasks
        self.pieces = [(S, p) for S in range(1 << n) for p in range(n) if not S >> p & 1]
        A = np.zeros((n, n))
        for u, v in E:
            A[u, v] = A[v, u] = 1
        self.A = A
        self.Smat = ((np.arange(1 << n)[:, None] >> np.arange(n)[None, :]) & 1).astype(float)

    def q_exact(self, S, p, x):
        sel = [i for i in range(self.n) if S >> i & 1]
        e = sum(x[u] * x[v] for u, v in self.E if S >> u & 1 and S >> v & 1)
        t = Fr(1, 2) - sum(x[i] for i in sel)
        d = sum(x[u] for u in self.N[p] if S >> u & 1)
        return e + t * d, t

    def float_values(self, X):
        """X: list of float weight vectors -> array (len(X), 2^n, n) of piece values (inf if infeasible)."""
        out = []
        for x in X:
            x = np.asarray(x, float)
            Y = self.Smat * x
            xs = Y.sum(1)
            eS = 0.5 * np.einsum('mi,ij,mj->m', Y, self.A, Y)
            t = 0.5 - xs
            D = Y @ self.A
            vals = eS[:, None] + t[:, None] * D
            feas = (t[:, None] >= -1e-12) & (self.Smat == 0) & (x[None, :] >= t[:, None] - 1e-12)
            out.append(np.where(feas, vals, np.inf))
        return np.array(out)


def bernstein_ok(T, S, p, corners):
    """corners: exact weight vectors of the cell's vertices (k+1 of them)."""
    k1 = len(corners)
    gv = []
    for x in corners:
        q, t = T.q_exact(S, p, x)
        if t < 0 or t > x[p]:
            return False
        gv.append(ONE50 - q)
    if any(g < 0 for g in gv):
        return False
    for i, j in itertools.combinations(range(k1), 2):
        m = [(a + b) / 2 for a, b in zip(corners[i], corners[j])]
        q, _ = T.q_exact(S, p, m)
        gm = ONE50 - q
        if 2 * gm - (gv[i] + gv[j]) / 2 < 0:   # b_ij = 2 g(m_ij) - (g_i + g_j)/2
            return False
    return True


def y_two(S, p1, p2, delta, x):
    """Half with S whole, class p1 minus delta, and the rest (to total 1/2) from class p2."""
    y = [x[i] if S >> i & 1 else Fr(0) for i in range(len(x))]
    s = Fr(1, 2) - sum(y) - x[p1]
    y[p1] = x[p1] - delta
    y[p2] = s + delta
    return y


def two_delta_range(S, p1, p2, corners):
    lo, hi = Fr(0), None
    for x in corners:
        s = Fr(1, 2) - sum(x[i] for i in range(len(x)) if S >> i & 1) - x[p1]
        lo = max(lo, -s)
        for h in (x[p1], x[p2] - s):
            hi = h if hi is None else min(hi, h)
    return lo, hi


def e_exact(T, y):
    return sum(y[u] * y[v] for u, v in T.E)


def bernstein_two_ok(T, S, p1, p2, corners):
    """Try a few constant offsets delta; return delta if certified."""
    lo, hi = two_delta_range(S, p1, p2, corners)
    if lo > hi:
        return None
    k1 = len(corners)
    for delta in (lo, hi, (lo + hi) / 2, (3 * lo + hi) / 4, (lo + 3 * hi) / 4):
        gv = [ONE50 - e_exact(T, y_two(S, p1, p2, delta, x)) for x in corners]
        if any(g < 0 for g in gv):
            continue
        good = True
        for i, j in itertools.combinations(range(k1), 2):
            m = [(a + b) / 2 for a, b in zip(corners[i], corners[j])]
            gm = ONE50 - e_exact(T, y_two(S, p1, p2, delta, m))
            if 2 * gm - (gv[i] + gv[j]) / 2 < 0:
                good = False; break
        if good:
            return delta
    return None


def certify(T, V, max_depth=40, top=60, preferred=(), log_every=2000, two_from=8, two_top=12):
    """V: list of k+1 exact weight vectors. Returns list of certified cells (lam corners, piece)."""
    k1 = len(V)
    def x_of(lam):
        return [sum(l * v[i] for l, v in zip(lam, V)) for i in range(T.n)]
    start = [tuple(Fr(int(i == j)) for j in range(k1)) for i in range(k1)]
    stack = [(start, 0)]
    done, failed = [], []
    while stack:
        cell, depth = stack.pop()
        corners = [x_of(l) for l in cell]
        mids = [x_of([(a + b) / 2 for a, b in zip(cell[i], cell[j])])
                for i, j in itertools.combinations(range(k1), 2)]
        pts = corners + mids
        vals = T.float_values([[float(c) for c in x] for x in pts])  # (pts, 2^n, n)
        worst = vals.max(0)                       # worst value over sample points, per piece
        order = np.argsort(worst, axis=None)[:top]
        ok = None
        for S, p in preferred:
            if bernstein_ok(T, S, p, corners):
                ok = (S, p); break
        for idx in ([] if ok else order):
            if not np.isfinite(worst.flat[idx]) or worst.flat[idx] > 0.02 + 1e-9:
                break
            S, p = np.unravel_index(idx, worst.shape)
            if bernstein_ok(T, int(S), int(p), corners):
                ok = (int(S), int(p)); break
        if not ok and depth >= two_from:
            # relaxed ranking at the centroid: pieces (S0, p2), then split one class p1 of S0
            cen = [sum(x[i] for x in corners) / k1 for i in range(T.n)]
            cv = T.float_values([[float(c) for c in cen]])[0]
            for idx in np.argsort(cv, axis=None)[:two_top]:
                if not np.isfinite(cv.flat[idx]):
                    break
                S0, p2 = map(int, np.unravel_index(idx, cv.shape))
                for p1 in range(T.n):
                    if S0 >> p1 & 1:
                        d = bernstein_two_ok(T, S0 & ~(1 << p1), p1, p2, corners)
                        if d is not None:
                            ok = (S0 & ~(1 << p1), p1, p2, d); break
                if ok:
                    break
        if (len(done) + len(failed)) % log_every == 0 and (done or failed):
            print(f'  certified {len(done)}, failed {len(failed)}, stack {len(stack)}, depth {depth}', flush=True)
        if ok:
            done.append((cell, ok))
        elif depth >= max_depth:
            failed.append(cell)
        else:
            # bisect the longest edge (in lam coordinates)
            i, j = max(itertools.combinations(range(k1), 2),
                       key=lambda e: sum((a - b) ** 2 for a, b in zip(cell[e[0]], cell[e[1]])))
            m = tuple((a + b) / 2 for a, b in zip(cell[i], cell[j]))
            c1 = list(cell); c1[i] = m
            c2 = list(cell); c2[j] = m
            stack += [(c1, depth + 1), (c2, depth + 1)]
    return done, failed


GROTZSCH = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)] + \
           [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]

if __name__ == '__main__':
    T = Template(11, GROTZSCH)
    f5 = Fr(1, 5)
    V0 = [f5] * 5 + [Fr(0)] * 6           # balanced C5 (a = 1/5)
    V1 = [Fr(0)] * 5 + [f5] * 5 + [Fr(0)]  # all weight on shadows (b = 1/5)
    V2 = [Fr(0)] * 10 + [Fr(1)]            # all weight on the apex (c = 1)
    lab = ['u0', 'u1', 'u2', 'u3', 'u4', 'w0', 'w1', 'w2', 'w3', 'w4', 'z']
    def piece(full, part):
        return (sum(1 << lab.index(v) for v in full), lab.index(part))
    preferred = [piece(['u0', 'u2', 'w0', 'w2', 'z'], 'u3'),          # H*
                 piece(['u0', 'u1', 'u3'], 'z'),
                 piece(['u0', 'u3', 'w0', 'w1', 'w2', 'w3'], 'w4'),
                 piece(['u0', 'u3', 'w0', 'w1', 'w2'], 'w3'),
                 piece(['u0', 'u2', 'w0', 'w2'], 'z'),
                 piece(['u0', 'u1', 'u3', 'z'], 'u2'),
                 piece(['w0', 'w1', 'w2', 'w3'], 'w4'),
                 piece(['w0', 'w1', 'w2'], 'w3')]
    done, failed = certify(T, [V0, V1, V2], preferred=preferred, max_depth=int(sys.argv[1]) if len(sys.argv) > 1 else 40)
    print('certified cells:', len(done), ' failed cells:', len(failed))
    lab = ['u0', 'u1', 'u2', 'u3', 'u4', 'w0', 'w1', 'w2', 'w3', 'w4', 'z']
    pieces = sorted({pc for _, pc in done})
    print('distinct halves used:', len(pieces))
    json.dump({'family': 'symmetric Grotzsch: x = l0*C5 + l1*shadows + l2*apex',
               'cells': [[[str(v) for v in lam] for lam in cell] + [[str(v) for v in pc]] for cell, pc in done],
               'failed': [[[str(v) for v in lam] for lam in cell] for cell in failed]},
              open('symmetric_certificate.json', 'w'))
