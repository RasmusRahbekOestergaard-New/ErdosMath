"""Polytope cells for the Grötzsch certificate (README §9). Floating-point screening; the
exact check is gverify2.py.

A cell is K' = {lo <= x <= hi, sum x = 1, g_k . x <= c_k for every side constraint k}. The side
constraints are
  * x(I) <= 1/2 - delta for the 16 maximal independent sets I (outside, Lemma E applies);
  * u_j <= u_0 (j = 1..4) and u_4 <= u_1 (the D5 fundamental domain F).
So the cells cover P_delta ∩ F exactly, and nothing outside it has to be certified.

Linear bounds on K' are Lagrangian: for any lam >= 0,
    min_{K'} a.x >= min_{box slice} (a + sum_k lam_k g_k).x - sum_k lam_k c_k,
and the minimum over the box slice is the exact greedy of gbox2.lin_min. Any lam >= 0 is
valid; the search chooses lam by exact one-dimensional breakpoint search (coordinate ascent
over the relevant constraints). A cell is empty if, for some lam >= 0, the right-hand side of
a = 0 is > 0 (Farkas).

The certificates are those of gbox2.py (LEMMA, FOLD, HALF, ST) with every linear minimum or
maximum taken over K' instead of the box slice.
"""
import numpy as np
from scipy.optimize import linprog
import gbox2 as gb
from gbox2 import (n, E, BITS, PS, PT, PU, NBR, MASKS, ADJM, LEMMAS, FOLD_P, FOLD_BAD, CF,
                   IND_ROWS, DELTA, tighten, center as box_center, edge_envs, subset_tables)

# side constraints g . x <= c
_G = [row for row in IND_ROWS]
_C = [0.5 - DELTA] * len(IND_ROWS)
for j in (1, 2, 3, 4):
    g = np.zeros(n); g[j] = 1; g[0] = -1
    _G.append(g); _C.append(0.0)
g = np.zeros(n); g[4] = 1; g[1] = -1
_G.append(g); _C.append(0.0)
SIDE_G = np.array(_G)
SIDE_C = np.array(_C)
NSIDE = len(SIDE_G)


def greedy_min(A, lo, hi):
    return gb.lin_min(A, lo, hi)


def cut_rows(cuts):
    """Rows (G, C) of the cuts [(mask, s)]: s = +1 is x(mask) <= 1/2, s = -1 is x(mask) >= 1/2."""
    G = np.array([s * BITS[m] for m, s in cuts]).reshape(-1, n)
    C = np.array([s * 0.5 for m, s in cuts])
    return G, C


class Cell:
    def __init__(self, lo, hi, cuts=()):
        self.lo, self.hi = lo, hi
        mx = -greedy_min(-SIDE_G, lo, hi)
        self.rel = np.nonzero(mx > SIDE_C + 1e-15)[0]
        self.G = SIDE_G[self.rel]
        self.C = SIDE_C[self.rel]
        if len(cuts):
            G, C = cut_rows(cuts)
            self.G = np.vstack([self.G, G]); self.C = np.concatenate([self.C, C])
            self.rel = np.arange(len(self.C))

    # ---------------------------------------------------------------- Lagrangian bounds
    def _phi(self, A, lam):
        """bound for rows A (k, n) with multipliers lam (k, r)."""
        return greedy_min(A + lam @ self.G, self.lo, self.hi) - lam @ self.C

    def lmin(self, A, rounds=2):
        A = np.atleast_2d(A).astype(float)
        k = len(A)
        r = len(self.rel)
        best = greedy_min(A, self.lo, self.hi)
        if r == 0:
            return best
        lam = np.zeros((k, r))
        for _ in range(rounds if r > 1 else 1):
            for q in range(r):
                g = self.G[q]
                base = A + np.delete(lam, q, 1) @ np.delete(self.G, q, 0) if r > 1 else A
                # breakpoints: (base_u - base_v) / (g_v - g_u) > 0
                du = base[:, :, None] - base[:, None, :]                  # base_u - base_v
                dg = g[None, None, :] - g[None, :, None]                   # g_v - g_u
                with np.errstate(divide='ignore', invalid='ignore'):
                    cand = np.where(np.abs(dg) > 1e-15, du / dg, -1.0)
                cand = cand.reshape(k, -1)
                cand = np.where(cand > 0, cand, 0.0)
                cand = np.concatenate([cand, np.zeros((k, 1))], 1)          # also lam_q = 0
                # evaluate phi at every candidate (k, m)
                m = cand.shape[1]
                rows = (base[:, None, :] + cand[:, :, None] * g[None, None, :]).reshape(-1, n)
                val = greedy_min(rows, self.lo, self.hi).reshape(k, m) - cand * self.C[q]
                other = (np.delete(lam, q, 1) * np.delete(self.C, q)[None, :]).sum(1) if r > 1 else 0
                val = val - other[:, None] if r > 1 else val
                j = val.argmax(1)
                lam[:, q] = cand[np.arange(k), j]
                best = np.maximum(best, val[np.arange(k), j])
        return best

    def lmax(self, A):
        return -self.lmin(-np.atleast_2d(A))

    def lam_lp(self, a):
        """Optimal multipliers (from the LP duals) for min a.x over K'; None if r = 0."""
        if len(self.rel) == 0:
            return np.zeros(0)
        res = linprog(a, A_ub=self.G, b_ub=self.C, A_eq=np.ones((1, n)), b_eq=[1],
                      bounds=list(zip(self.lo, self.hi)), method='highs')
        if res.status != 0:
            return np.zeros(len(self.rel))
        return np.maximum(-res.ineqlin.marginals, 0)

    def lmin_lp(self, A):
        """Lagrangian bound with LP-optimal multipliers (what gverify2 uses)."""
        A = np.atleast_2d(A).astype(float)
        out = greedy_min(A, self.lo, self.hi)
        if len(self.rel) == 0:
            return out
        lam = np.array([self.lam_lp(a) for a in A])
        return np.maximum(out, self._phi(A, lam))

    def lmax_lp(self, A):
        return -self.lmin_lp(-np.atleast_2d(A))

    # ---------------------------------------------------------------- emptiness and a centre
    def empty_or_center(self):
        """None if K' is empty (LP), else a point near the centre of K'."""
        lo, hi = self.lo, self.hi
        r = len(self.rel)
        if r == 0:
            return box_center(lo, hi)
        w = np.maximum(hi - lo, 1e-12)
        # maximise t: g.x + t |g| <= c, x - lo >= t w, hi - x >= t w, sum x = 1
        nv = n + 1
        cobj = np.zeros(nv); cobj[-1] = -1
        Aub = [np.append(g, np.linalg.norm(g)) for g in self.G]
        bub = list(self.C)
        for v in range(n):
            a = np.zeros(nv); a[v] = -1; a[-1] = w[v]; Aub.append(a); bub.append(-lo[v])
            a = np.zeros(nv); a[v] = 1; a[-1] = w[v]; Aub.append(a); bub.append(hi[v])
        Aeq = np.zeros((1, nv)); Aeq[0, :n] = 1
        res = linprog(cobj, A_ub=np.array(Aub), b_ub=bub, A_eq=Aeq, b_eq=[1],
                      bounds=[(None, None)] * nv, method='highs')
        if res.status != 0:
            return None
        if res.x[-1] < 0:
            # maybe empty: minimise the largest side violation over the box slice
            nv2 = n + 1
            c2 = np.zeros(nv2); c2[-1] = 1
            A2 = np.array([np.append(g, -1.0) for g in self.G])
            res2 = linprog(c2, A_ub=A2, b_ub=self.C, A_eq=Aeq, b_eq=[1],
                           bounds=[(l, h) for l, h in zip(lo, hi)] + [(None, None)], method='highs')
            if res2.status != 0 or res2.fun > 1e-12:
                return None
            return res2.x[:n]
        return res.x[:n]


# ------------------------------------------------------------------ certificates on K'

def lemma_rows(L, cell):
    act = cell.hi[L.Uarr] > 0 if len(L.U) else np.zeros(0, bool)
    return np.vstack([L.rows, L.beta[act]]) if act.any() else L.rows


def lemma_margin(L, cell):
    return cell.lmin(lemma_rows(L, cell)).min()


def lemma_ok_lp(L, cell):
    R = lemma_rows(L, cell)
    m = cell.lmin(R)
    bad = m < 0
    if not bad.any():
        return True
    return cell.lmin_lp(R[bad]).min() >= 0


def fold_margins(cell, EV, EC):
    pl = cell.lmin(FOLD_P) - 0.4
    ph = cell.lmax(FOLD_P) - 0.4
    slope = 0.15 - CF * (pl + ph)
    vec = slope[:, None] * FOLD_P - FOLD_BAD @ EV
    const = -0.4 * slope + CF * pl * ph - FOLD_BAD @ EC
    return cell.lmin(vec) + const, (pl, ph)


def fold_margin_lp(k, cell, EV, EC):
    P = FOLD_P[k]
    pl = cell.lmin_lp(P)[0] - 0.4
    ph = cell.lmax_lp(P)[0] - 0.4
    slope = 0.15 - CF * (pl + ph)
    vec = slope * P - FOLD_BAD[k] @ EV
    const = -0.4 * slope + CF * pl * ph - FOLD_BAD[k] @ EC
    return cell.lmin_lp(vec)[0] + const


def half_upper(S, p, cell, c, EV, EC, lp=False):
    bS = BITS[S]; bD = BITS[S & NBR[p]]
    vec = np.zeros(n); const = 0.0
    for k, (a, b) in enumerate(E):
        if S >> a & 1 and S >> b & 1:
            vec += EV[k]; const += EC[k]
    ta = -bS
    lm = cell.lmin_lp if lp else cell.lmin
    rng = lm(np.array([bS, -bS, bD, -bD]))
    tl = 0.5 + rng[1]; th = 0.5 - rng[0]; dl = rng[2]; dh = -rng[3]
    tc = 0.5 - bS @ c; dc = bD @ c
    e3 = th * dc + dl * tc - th * dl
    e4 = tl * dc + dh * tc - tl * dh
    w3 = 1.0 if e3 < e4 - gb.TIE else (0.0 if e4 < e3 - gb.TIE else 0.5)
    vec += w3 * (th * bD + dl * ta) + (1 - w3) * (tl * bD + dh * ta)
    const += w3 * (dl * 0.5 - th * dl) + (1 - w3) * (dh * 0.5 - tl * dh)
    return (cell.lmax_lp if lp else cell.lmax)(vec)[0] + const


def mu_range(S, T, cell):
    """[min, max] over K' of mu = (1/2 - x(S)) / x(T), by two Charnes-Cooper LPs
    (y = x / x(T), tau = 1 / x(T)); the result is checked exactly by gverify2."""
    bS, bT = BITS[S], BITS[T]
    if cell.lmin(bT)[0] <= 0:
        return None
    # variables y (n), tau; constraints: bT.y = 1, sum y = tau, lo tau <= y <= hi tau, G y <= C tau
    nv = n + 1
    Aeq = np.zeros((2, nv)); Aeq[0, :n] = bT; Aeq[1, :n] = 1; Aeq[1, n] = -1
    beq = [1, 0]
    Aub = []; bub = []
    for v in range(n):
        a = np.zeros(nv); a[v] = -1; a[n] = cell.lo[v]; Aub.append(a); bub.append(0)
        a = np.zeros(nv); a[v] = 1; a[n] = -cell.hi[v]; Aub.append(a); bub.append(0)
    for g, c in zip(cell.G, cell.C):
        a = np.zeros(nv); a[:n] = g; a[n] = -c; Aub.append(a); bub.append(0)
    obj = np.zeros(nv); obj[:n] = -bS; obj[n] = 0.5          # mu = 0.5 tau - bS.y
    out = []
    for sgn in (1, -1):
        res = linprog(sgn * obj, A_ub=np.array(Aub), b_ub=bub, A_eq=Aeq, b_eq=beq,
                      bounds=[(0, None)] * nv, method='highs')
        if res.status != 0:
            return None
        out.append(sgn * res.fun)
    return max(out[0], 0.0), min(out[1], 1.0)


def st_upper(S, T, cell, EV, EC, r, lp=False):
    best = -np.inf
    for mu in r:
        vec = np.zeros(n); const = 0.0
        for k, (a, b) in enumerate(E):
            sa, sb, ta, tb = S >> a & 1, S >> b & 1, T >> a & 1, T >> b & 1
            kk = 1.0 if (sa and sb) else (mu if ((sa and tb) or (ta and sb)) else (mu * mu if (ta and tb) else 0))
            if kk:
                vec += kk * EV[k]; const += kk * EC[k]
        best = max(best, (cell.lmax_lp if lp else cell.lmax)(vec)[0] + const)
    return best


# stacked lemma data for vectorised pointwise ranking
_LROWS = [np.vstack([L.rows, L.beta]) if len(L.U) else L.rows for L in LEMMAS]
EAB = np.array(E)


def sample_points(cell, c, k=8, rng=np.random.default_rng(12345)):
    """The centre plus k vertices of K' (LPs with random objectives)."""
    pts = [c]
    for _ in range(k):
        a = rng.normal(size=n)
        if len(cell.rel):
            res = linprog(a, A_ub=cell.G, b_ub=cell.C, A_eq=np.ones((1, n)), b_eq=[1],
                          bounds=list(zip(cell.lo, cell.hi)), method='highs')
            if res.status == 0:
                pts.append(res.x)
        else:
            R = 1 - cell.lo.sum(); x = cell.lo.copy()
            for v in np.argsort(a):
                t = min(cell.hi[v] - cell.lo[v], R); x[v] += t; R -= t
            pts.append(x)
    return np.array(pts)


def lemma_ok_final(L, cell):
    R = lemma_rows(L, cell)
    m = greedy_min(R, cell.lo, cell.hi)
    bad = m < 0
    return (not bad.any()) or cell.lmin_lp(R[bad]).min() >= 0


def half_feasible_lp(S, p, cell):
    bS = BITS[S].copy(); rows = np.array([-bS, bS + np.eye(n)[p]])
    m = cell.lmin_lp(rows)
    return -m[0] <= 0.5 and m[1] >= 0.5


def st_feasible_lp(S, T, cell):
    bS, bT = BITS[S], BITS[T]
    m = cell.lmin_lp(np.array([-bS, bS + bT, bT]))
    return -m[0] <= 0.5 and m[1] >= 0.5 and m[2] > 0


# ------------------------------------------------------------------ ORDER certificates
# ORDER(pi): fill a half greedily along the vertex order pi. Where the fill stops at position k,
# i.e. on the piece  x(v_1..v_{k-1}) <= 1/2 <= x(v_1..v_k)  of K', this is the half
# ({v_1..v_{k-1}}, v_k), which is feasible on the whole piece. The pieces cover K' (prefix
# sums run from 0 to 1), so f <= 1/50 on K' once every non-empty piece has a HALF bound.

def sub_cell(cell, G, C):
    s = Cell.__new__(Cell)
    s.lo, s.hi = cell.lo, cell.hi
    s.G = np.vstack([cell.G.reshape(-1, n), G]); s.C = np.concatenate([cell.C, C])
    s.rel = np.arange(len(s.C))
    return s


def order_pieces(perm, cell):
    """[(S, p, G, C)] for the pieces of ORDER(perm) not excluded by Lagrangian bounds."""
    out = []
    pre = np.zeros(n); S = 0
    for v in perm:
        nxt = pre.copy(); nxt[v] = 1
        lo_pre = cell.lmin(pre)[0] if S else 0.0
        hi_nxt = cell.lmax(nxt)[0]
        if lo_pre <= 0.5 and hi_nxt >= 0.5:
            out.append((S, int(v), np.array([pre, -nxt]), np.array([0.5, -0.5])))
        if lo_pre > 0.5:
            break
        pre = nxt; S |= 1 << int(v)
    return out


def order_ok(perm, cell):
    for S, p, G, C in order_pieces(perm, cell):
        sub = sub_cell(cell, G, C)
        c = sub.empty_or_center()
        if c is None:
            continue                        # empty piece (gverify2 proves it by Farkas)
        EV, EC = edge_envs(cell.lo, cell.hi, c)
        if half_upper(S, p, sub, c, EV, EC, lp=True) > 0.02:
            return False
    return True


def fill_values(perm, X):
    """e(greedy half along perm) at the points X."""
    Xp = X[:, perm]
    before = np.cumsum(Xp, 1) - Xp
    Y = np.zeros_like(X)
    Y[:, perm] = np.clip(np.minimum(Xp, 0.5 - before), 0, None)
    return 0.5 * np.einsum('mi,ij,mj->m', Y, ADJM, Y)


def order_candidates(X, c):
    """Orders built from the best (S, p) half at each sample point: S (vertices with fewest
    neighbours inside S first), then p, then the rest by weighted neighbours in S + p."""
    perms = set()
    for x in X:
        xs = BITS @ x
        es = 0.5 * np.einsum('ki,ij,kj->k', BITS * x, ADJM, BITS * x)
        best = []
        for p in range(n):
            Ss = np.nonzero(((MASKS >> p) & 1) == 0)[0]
            t = 0.5 - xs[Ss]; ok = (t >= 0) & (t <= x[p]); Ss = Ss[ok]
            if len(Ss):
                val = es[Ss] + (0.5 - xs[Ss]) * (BITS[Ss & NBR[p]] @ x)
                k = np.argsort(val)[:2]
                best += [(val[i], int(Ss[i]), p) for i in k]
        best.sort()
        for _, S, p in best[:3]:
            inS = [v for v in range(n) if S >> v & 1]
            inS.sort(key=lambda v: ADJM[v, inS] @ c[inS])
            used = inS + [p]
            rest = [v for v in range(n) if v not in used]
            rest.sort(key=lambda v: ADJM[v, used] @ c[used])
            perms.add(tuple(used + rest))
    return [np.array(q) for q in perms]


def check_cell(lo, hi, top=4, cuts=()):
    """('E',) if K' is empty, ('L', cert) if a certificate holds on K', else None."""
    t = tighten(lo, hi)
    if t is None:
        return ('E',)
    lo, hi = t
    cell = Cell(lo, hi, cuts)
    c = cell.empty_or_center()
    if c is None:
        return ('E',)
    X = sample_points(cell, c)
    # LEMMA: rank by (F) and brackets at the sample points (g = sum x_u beta_u)
    sc = []
    for L, R in zip(LEMMAS, _LROWS):
        V = X @ R.T
        f = V[:, :len(L.rows)].min()
        g = (V[:, len(L.rows):] * X[:, L.Uarr]).sum(1).min() if len(L.U) else 0.0
        sc.append(min(f, g, (V[:, len(L.rows):].min() if len(L.U) else 0.0)))
    sc = np.array(sc)
    for k in np.argsort(-sc)[:top]:
        if sc[k] < -0.01:
            break
        if lemma_ok_final(LEMMAS[k], cell):
            return ('L', ('lemma', int(k)))
    EV, EC = edge_envs(lo, hi, c)
    # FOLD: rank by the true G at the sample points
    q = X @ FOLD_P.T - 0.4
    bad = (X[:, EAB[:, 0]] * X[:, EAB[:, 1]]) @ FOLD_BAD.T
    G = (0.15 * q - CF * q * q - bad).min(0)
    for j in np.argsort(-G)[:top]:
        if G[j] < 0:
            break
        if fold_margin_lp(int(j), cell, EV, EC) >= 0:
            return ('L', ('fold', int(j)))
    # HALF (S, p): value at the sample points, feasible at all of them
    xs = X @ BITS.T                                    # (m, 2048)
    es = 0.5 * np.einsum('kmi,ij,kmj->km', BITS[None] * X[:, None, :], ADJM, BITS[None] * X[:, None, :])
    worst = None
    cand = []
    for p in range(n):
        Ss = np.nonzero(((MASKS >> p) & 1) == 0)[0]
        tS = 0.5 - xs[:, Ss]
        feas = ((tS >= 0) & (tS <= X[:, p:p + 1])).all(0)
        Ss = Ss[feas]
        if len(Ss) == 0:
            continue
        d = X @ BITS[Ss & NBR[p]].T
        val = (es[:, Ss] + (0.5 - xs[:, Ss]) * d).max(0)
        cand.extend(zip(val.tolist(), Ss.tolist(), [p] * len(Ss)))
    cand.sort()
    for v, S, p in cand[:top]:
        if v > 0.02:
            break
        if half_feasible_lp(S, p, cell) and half_upper(S, p, cell, c, EV, EC, lp=True) <= 0.02:
            return ('L', ('half', (S, p)))
    # ST (S, T)
    xS, xT = xs[:, PS], xs[:, PT]
    tt = 0.5 - xS
    feas = ((tt >= 0) & (xT - tt >= 0) & (xT > 0)).all(0)
    idx = np.nonzero(feas)[0]
    if len(idx):
        S_, T_, U_ = PS[idx], PT[idx], PU[idx]
        mu = tt[:, idx] / xT[:, idx]
        val = (es[:, S_] + mu * (es[:, U_] - es[:, S_] - es[:, T_]) + mu ** 2 * es[:, T_]).max(0)
        for k in np.argsort(val)[:top]:
            if val[k] > 0.02:
                break
            S, T = int(S_[k]), int(T_[k])
            if not st_feasible_lp(S, T, cell):
                continue
            r = mu_range(S, T, cell)
            if r is not None and st_upper(S, T, cell, EV, EC, r, lp=True) <= 0.02:
                return ('L', ('st', (S, T)))
    # ORDER(pi)
    perms = order_candidates(X, c)
    vals = [fill_values(q, X).max() for q in perms]
    for k in np.argsort(vals)[:top]:
        if vals[k] > 0.02:
            break
        if order_ok(perms[k], cell):
            return ('L', ('order', tuple(int(v) for v in perms[k])))
    LAST_FAIL[0] = (cell, perms[int(np.argmin(vals))] if perms else None)
    return None


LAST_FAIL = [None]


def cut_mask():
    """After a failed check_cell: a mask S for an 'H' cut x(S) = 1/2 through the middle
    breakpoint of the best order's pieces, or None (then split a coordinate)."""
    cell, q = LAST_FAIL[0]
    if q is None:
        return None
    pcs = order_pieces(q, cell)
    return pcs[len(pcs) // 2][0] if len(pcs) >= 2 else None
