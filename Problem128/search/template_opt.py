"""Continuous max-min half density for blow-ups of a fixed triangle-free template.

For a template H on k vertices and weights x in the simplex (sum x = 1), define
    f_H(x) = min { e(y) : 0 <= y <= x, sum y = 1/2 },  e(y) = sum_{uv in E(H)} y_u y_v.
A minimiser exists with at most one fractional coordinate (transfer between two
partial classes is affine minus A_uv t^2, i.e. concave), so
    f_H(x) = min over (S, p), p notin S, x(S) <= 1/2 <= x(S) + x_p of
             e(S) + (1/2 - x(S)) * x(N(p) cap S).
If max_x f_H(x) <= 1/50 then every blow-up of H on n vertices (integer class
sizes, any n, zero classes allowed) has a set of floor(n/2) vertices spanning at
most n^2/50 edges. (Integer class sizes make the minimiser integral; lowering the
size from n/2 to floor(n/2) cannot increase the minimum; f is 2-homogeneous.)

This script maximises f_H numerically (local ascent with a trust-region LP on
the near-active pieces, many random starts). It is a heuristic search: a value
<= 1/50 here is evidence, not a proof.
"""
import sys, json, itertools
import numpy as np
from scipy.optimize import linprog


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    E = []
    b = 0
    for j in range(1, n):
        for i in range(j):
            if bits[b]:
                E.append((i, j))
            b += 1
    return n, E


class Template:
    def __init__(self, n, E):
        self.n, self.E = n, E
        A = np.zeros((n, n))
        for u, v in E:
            A[u, v] = A[v, u] = 1
        self.A = A
        M = 1 << n
        self.S = ((np.arange(M)[:, None] >> np.arange(n)[None, :]) & 1).astype(float)  # M x n

    def pieces(self, x):
        """Values of all (S,p) pieces at x; +inf where infeasible. Returns (vals M x n, xs, t, D)."""
        S, A = self.S, self.A
        Y = S * x                       # M x n  selected weights
        xs = Y.sum(1)                   # x(S)
        eS = 0.5 * np.einsum('mi,ij,mj->m', Y, A, Y)
        t = 0.5 - xs                    # amount taken from the partial class
        D = Y @ A                       # D[m,p] = x(N(p) cap S)
        vals = eS[:, None] + t[:, None] * D
        feas = (t[:, None] >= -1e-12) & (S == 0) & (x[None, :] >= t[:, None] - 1e-12)
        vals = np.where(feas, vals, np.inf)
        return vals, t, D

    def f(self, x):
        vals, _, _ = self.pieces(x)
        i = np.argmin(vals)
        return vals.flat[i], np.unravel_index(i, vals.shape)

    def grad_piece(self, x, m, p, t, D):
        """Gradient of piece (S_m, p) w.r.t. x."""
        s = self.S[m]
        Y = s * x
        g = s * (self.A @ Y)            # d e(S) / d x_w for w in S
        g += s * (-D[m, p] + t[m] * self.A[p])  # d/dx_w [t * D] for w in S
        return g


def ascend(T, x, iters=400, r0=0.05, tol=1e-12, delta=2e-3):
    n = T.n
    r = r0
    fx, _ = T.f(x)
    for _ in range(iters):
        vals, t, D = T.pieces(x)
        act = np.argwhere(vals <= fx + delta)
        if len(act) > 4000:
            order = np.argsort(vals[act[:, 0], act[:, 1]])[:4000]
            act = act[order]
        ms, ps = act[:, 0], act[:, 1]
        Sm = T.S[ms]
        G = Sm * ((Sm * x) @ T.A - D[ms, ps][:, None] + t[ms][:, None] * T.A[ps])
        q = vals[act[:, 0], act[:, 1]]
        # variables d (n), s (scalar); maximise s s.t. q_j + G_j d >= s
        c = np.zeros(n + 1); c[-1] = -1
        A_ub = np.hstack([-G, np.ones((len(act), 1))])
        b_ub = q
        A_eq = np.hstack([np.ones((1, n)), np.zeros((1, 1))]); b_eq = [0.0]
        bounds = [(max(-r, -x[i]), r) for i in range(n)] + [(None, None)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
        if res.status != 0:
            r *= 0.5
            if r < 1e-10: break
            continue
        d = res.x[:n]
        xn = np.clip(x + d, 0, None); xn /= xn.sum()
        fn, _ = T.f(xn)
        if fn > fx + tol:
            x, fx = xn, fn
            r = min(r * 1.5, 0.2)
        else:
            r *= 0.5
            delta *= 0.7
            if r < 1e-9: break
    return x, fx


def induced_faces(n, E):
    """Vertex sets of induced C5s and induced Petersen subgraphs."""
    import networkx as nx
    from networkx.algorithms import isomorphism as iso
    g = nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(E)
    faces = set()
    for pat in (nx.cycle_graph(5), nx.petersen_graph()):
        GM = iso.GraphMatcher(g, pat)
        for mp in GM.subgraph_isomorphisms_iter():   # induced by definition
            faces.add(frozenset(mp))
    return [sorted(f) for f in faces]


def search(n, E, starts=60, seed=0, face_starts=6, max_faces=None):
    """Returns (best f, x, best f among end points whose support is not a C5/Petersen face)."""
    T = Template(n, E)
    rng = np.random.default_rng(seed)
    faces = induced_faces(n, E)
    if max_faces is not None and len(faces) > max_faces:
        faces = [faces[i] for i in rng.choice(len(faces), max_faces, replace=False)]
    best = (-1, None)
    inits = [np.ones(n) / n]
    for _ in range(starts):
        inits.append(rng.dirichlet(np.ones(n) * rng.choice([0.3, 1.0, 3.0])))
    for F in faces:
        u = np.zeros(n); u[F] = 1 / len(F)
        for _ in range(face_starts):
            eps = rng.choice([0.003, 0.01, 0.03, 0.1])
            z = rng.dirichlet(np.ones(n) * 0.5)
            inits.append((1 - eps) * u + eps * z)
    for x0 in inits:
        x, fx = ascend(T, x0)
        if fx > best[0]:
            best = (fx, x)
    return best, len(faces)


if __name__ == '__main__':
    path = sys.argv[1]
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    face_starts = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    max_faces = int(sys.argv[4]) if len(sys.argv) > 4 else None
    out = []
    for idx, line in enumerate(open(path)):
        if not line.strip():
            continue
        n, E = parse_g6(line)
        (fx, x), nfaces = search(n, E, starts=starts, seed=idx, face_starts=face_starts, max_faces=max_faces)
        rec = dict(g6=line.strip(), n=n, m=len(E), faces=nfaces, face_starts=face_starts, max_faces=max_faces, random_starts=starts, best=fx, ratio_to_1_50=fx * 50,
                   exceeds=bool(fx > 0.02 + 1e-9),
                   weights=[round(float(v), 6) for v in x])
        out.append(rec)
        print(f"{line.strip():20s} n={n} m={len(E)} faces={nfaces} max f ~ {fx:.9f}  50*f = {fx*50:.8f}  support={int((x>1e-7).sum())}", flush=True)
    json.dump(out, open(path.replace('.g6', '.opt.json'), 'w'), indent=1)
