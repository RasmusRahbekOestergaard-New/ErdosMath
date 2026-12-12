"""Box cells for the Grötzsch certificate, version 2 (README §8). Floating-point screening;
the same bounds are recomputed exactly in gverify.py.

Cell: K = {x : lo <= x <= hi, sum x = 1}. Every certificate is reduced to a LINEAR bound on K
(minimised exactly by greedy filling):
* products x_a x_b, or (alpha.x)(beta.x), are replaced by McCormick envelopes (the one that is
  tighter at the centre of K);
* -(P.x - 2/5)^2 (concave) is replaced by its chord over the range of P.x on K.

Certificates:
* EASY I (Lemma E): x(I) >= 1/2 - 427/10000 on K for an independent set I. Take I whole and the
  fraction mu = t/x(R) of every other class (t = 1/2 - x(I) <= delta, R = V \\ I). Then
  e(y) <= t x(I) + mu^2 e(R) <= t/2 - t^2 + t^2/4 (weighted Mantel: e(R) <= x(R)^2/4), and
  t/2 - 3t^2/4 <= 1/50 for 0 <= t <= 0.0427. If t < 0, I alone already has weight >= 1/2.
* LEMMA (C, sigma): exists_half_le_strong; (F) linear, g = sum_u x_u beta_u(x), beta_u linear.
* FOLD (pi, i): exists_half_fold with phi(P) >= max(0, 1/50 - 3/20 (P - 2/5)):
  G = 3/20 (P - 2/5) - (45/160)(P - 2/5)^2 - Bad >= 0.
* HALF (S, p): y = x on S plus t = 1/2 - x(S) of class p; e(y) = e(S) + t x(N(p) ∩ S).
* ST (S, T): y = x on S, mu x on T; e(y) <= max over mu in {M_lo, M_hi} of Phi_mu(x).
"""
import numpy as np
from gcert_core import (n, E, ADJ, FACES, lfold, nbr_count, all_leans, fold_maps, bad_edges)

DELTA = 0.0427
TIE = 1e-12          # McCormick ties (|e3 - e4| <= TIE) use the average of both envelopes
CF = 45 / 160
EA = np.array([a for a, b in E]); EB = np.array([b for a, b in E]); NE = len(E)
EIDX = {}
for k, (a, b) in enumerate(E):
    EIDX[(a, b)] = EIDX[(b, a)] = k

# ------------------------------------------------------------------ linear tools on K

def lin_min(A, lo, hi):
    A = np.atleast_2d(A)
    R = 1.0 - lo.sum()
    cap = hi - lo
    order = np.argsort(A, axis=1)
    a_sorted = np.take_along_axis(A, order, 1)
    c_sorted = cap[order]
    cum = np.cumsum(c_sorted, 1)
    take = np.clip(np.minimum(c_sorted, R - (cum - c_sorted)), 0, None)
    return A @ lo + (a_sorted * take).sum(1)

def lin_max(A, lo, hi):
    return -lin_min(-np.atleast_2d(A), lo, hi)

def tighten(lo, hi):
    lo = lo.copy(); hi = hi.copy()
    for _ in range(2):
        s_lo, s_hi = lo.sum(), hi.sum()
        if s_lo > 1 or s_hi < 1:
            return None
        lo = np.maximum(lo, 1 - (s_hi - hi))
        hi = np.minimum(hi, 1 - (s_lo - lo))
    if (lo > hi).any():
        return None
    return lo, hi

def center(lo, hi):
    cap = hi - lo
    R = 1 - lo.sum()
    tot = cap.sum()
    return lo + cap * (R / tot if tot > 0 else 0)

def env_over(ua, ul, uh, va, vl, vh, uc, vc):
    """Linear over-estimator (vector, const) of u*v, u = ua.x in [ul,uh], v = va.x in [vl,vh];
    the McCormick envelope that is smaller at the centre (uc, vc)."""
    e3 = uh * vc + vl * uc - uh * vl
    e4 = ul * vc + vh * uc - ul * vh
    if e3 <= e4:
        return uh * va + vl * ua, -uh * vl
    return ul * va + vh * ua, -ul * vh

def edge_envs(lo, hi, c):
    """Over-estimators of x_a x_b for every edge: (NE, n) vectors and (NE,) constants."""
    V = np.zeros((NE, n)); C = np.zeros(NE)
    for k, (a, b) in enumerate(E):
        e3 = hi[a] * c[b] + lo[b] * c[a] - hi[a] * lo[b]
        e4 = lo[a] * c[b] + hi[b] * c[a] - lo[a] * hi[b]
        w3 = 1.0 if e3 < e4 - TIE else (0.0 if e4 < e3 - TIE else 0.5)   # ties: average
        V[k, b] += w3 * hi[a] + (1 - w3) * lo[a]; V[k, a] += w3 * lo[b] + (1 - w3) * hi[b]
        C[k] = -w3 * hi[a] * lo[b] - (1 - w3) * lo[a] * hi[b]
    return V, C

# ------------------------------------------------------------------ certificates

def independent_sets():
    ind = [m for m in range(1 << n) if all(not (m >> a & 1 and m >> b & 1) for a, b in E)]
    s = set(ind)
    return [m for m in ind if not any((m | (1 << v)) != m and (m | (1 << v)) in s for v in range(n))]

MAXIND = independent_sets()
IND_ROWS = np.array([[m >> v & 1 for v in range(n)] for m in MAXIND], float)


class Lemma:
    def __init__(self, C, sigma):
        w = np.zeros(n)
        for v in range(n):
            if v not in C:
                k = nbr_count(C, v)
                w[v] = 3 if k == 0 else (1 if k == 1 else 0)
        self.U = [v for v in range(n) if w[v] > 0]
        Lu = {u: np.zeros(n) for u in self.U}
        rows = []
        for i in range(5):
            f = lfold(C, sigma, i)
            m = lambda j: np.array([1.0 if f[v] == j else 0.0 for v in range(n)])
            t = 0.5 - (m(i) + m((i + 2) % 5))
            rows.append(t)
            for p in ((i + 3) % 5, (i + 4) % 5):
                rows.append(m(p) - t)
                for a, b in bad_edges(f, {i, (i + 2) % 5, p}):
                    ua, ub = a in Lu, b in Lu
                    if ua and ub:
                        Lu[a][b] += 0.05; Lu[b][a] += 0.05
                    elif ua:
                        Lu[a][b] += 0.1
                    else:
                        Lu[b][a] += 0.1
        self.rows = np.array(rows)
        self.beta = np.array([3 * w[u] / 100 + w[u] / 50 * w - Lu[u] for u in self.U]).reshape(-1, n)
        self.Uarr = np.array(self.U, int)

    def ok(self, lo, hi):
        if lin_min(self.rows, lo, hi).min() < 0:
            return False
        act = hi[self.Uarr] > 0 if len(self.U) else np.zeros(0, bool)
        return not act.any() or lin_min(self.beta[act], lo, hi).min() >= 0


LEMMAS = [Lemma(C, sg) for C in FACES for sg in all_leans(C)]

FOLD_TAGS = [(f, i) for f in fold_maps() for i in range(5)]
FOLD_P = np.array([[1.0 if f[v] in (i, (i + 2) % 5) else 0.0 for v in range(n)] for f, i in FOLD_TAGS])
FOLD_BAD = np.array([[1.0 if (a, b) in set(bad_edges(f, set(range(5)))) else 0.0 for a, b in E]
                     for f, i in FOLD_TAGS])


def fold_margins(lo, hi, c, EV, EC):
    pl = lin_min(FOLD_P, lo, hi) - 0.4
    ph = lin_max(FOLD_P, lo, hi) - 0.4
    # G >= 0.15 q + CF (ql qh - (ql+qh) q) - Bad_over,  q = P.x - 0.4 (s = 1 on K)
    slope = 0.15 - CF * (pl + ph)
    vec = slope[:, None] * FOLD_P - FOLD_BAD @ EV
    const = -0.4 * slope + CF * pl * ph - FOLD_BAD @ EC
    return lin_min(vec, lo, hi) + const


# (S, p) halves and (S, T) halves: candidate tables
MASKS = np.arange(1 << n)
BITS = ((MASKS[:, None] >> np.arange(n)[None, :]) & 1).astype(float)
ADJM = np.zeros((n, n))
for a, b in E:
    ADJM[a, b] = ADJM[b, a] = 1
_S, _T = [], []
for m in range(1 << n):
    t = m
    while t:
        _S.append(m ^ t); _T.append(t)
        t = (t - 1) & m
PS = np.array(_S); PT = np.array(_T); PU = PS | PT
NBR = [sum(1 << u for u in range(n) if ADJ[p][u]) for p in range(n)]


def subset_tables(x):
    Y = BITS * x
    return Y.sum(1), 0.5 * np.einsum('mi,ij,mj->m', Y, ADJM, Y)


def half_upper(S, p, lo, hi, c, EV, EC):
    """Upper bound over K of e(S) + t d,  t = 1/2 - x(S),  d = x(N(p) ∩ S)."""
    bS = BITS[S]; bD = BITS[S & NBR[p]]
    vec = np.zeros(n); const = 0.0
    for k, (a, b) in enumerate(E):
        if S >> a & 1 and S >> b & 1:
            vec += EV[k]; const += EC[k]
    ta = -bS; tl = 0.5 - lin_max(bS, lo, hi)[0]; th = 0.5 - lin_min(bS, lo, hi)[0]
    dl = lin_min(bD, lo, hi)[0]; dh = lin_max(bD, lo, hi)[0]
    tc = 0.5 - bS @ c; dc = bD @ c
    # t = 0.5 + ta.x : envelope in terms of u = t, v = d (affine forms)
    e3 = th * dc + dl * tc - th * dl
    e4 = tl * dc + dh * tc - tl * dh
    w3 = 1.0 if e3 < e4 - TIE else (0.0 if e4 < e3 - TIE else 0.5)
    vec += w3 * (th * bD + dl * ta) + (1 - w3) * (tl * bD + dh * ta)
    const += w3 * (dl * 0.5 - th * dl) + (1 - w3) * (dh * 0.5 - tl * dh)
    return lin_max(vec, lo, hi)[0] + const


def mu_range(S, T, lo, hi, iters=40):
    bS, bT = BITS[S], BITS[T]
    Tmin = lin_min(bT, lo, hi)[0]
    if Tmin <= 0:
        return None
    tmin = 0.5 - lin_max(bS, lo, hi)[0]; tmax = 0.5 - lin_min(bS, lo, hi)[0]
    Tmax = lin_max(bT, lo, hi)[0]
    a, b = max(tmin, 0) / Tmax, tmax / Tmin
    l, r = a, b
    for _ in range(iters):
        mid = (l + r) / 2
        if lin_max((0.5 - bS - mid * bT)[None], lo, hi)[0] <= 0: r = mid
        else: l = mid
    hiM = min(r, 1.0)
    l, r = a, b
    for _ in range(iters):
        mid = (l + r) / 2
        if lin_min((0.5 - bS - mid * bT)[None], lo, hi)[0] >= 0: l = mid
        else: r = mid
    return max(l, 0.0), hiM


def st_upper(S, T, lo, hi, EV, EC, r):
    best = -np.inf
    for mu in r:
        vec = np.zeros(n); const = 0.0
        for k, (a, b) in enumerate(E):
            sa, sb, ta, tb = S >> a & 1, S >> b & 1, T >> a & 1, T >> b & 1
            kk = 1.0 if (sa and sb) else (mu if ((sa and tb) or (ta and sb)) else (mu * mu if (ta and tb) else 0))
            if kk:
                vec += kk * EV[k]; const += kk * EC[k]
        best = max(best, lin_max(vec, lo, hi)[0] + const)
    return best


def check_box(lo, hi, top=6):
    # Lemma E
    m = lin_min(IND_ROWS, lo, hi)
    j = int(m.argmax())
    if m[j] >= 0.5 - DELTA:
        return ('easy', j)
    for k, L in enumerate(LEMMAS):
        if L.ok(lo, hi):
            return ('lemma', k)
    c = center(lo, hi)
    EV, EC = edge_envs(lo, hi, c)
    mg = fold_margins(lo, hi, c, EV, EC)
    j = int(mg.argmax())
    if mg[j] >= 0:
        return ('fold', j)
    # (S, p) halves feasible on K, best at the centre first
    amin = lin_min(BITS, lo, hi); amax = lin_max(BITS, lo, hi)
    xs, es = subset_tables(c)
    cand = []
    for p in range(n):
        Ss = np.nonzero((amax <= 0.5) & ((MASKS >> p) & 1 == 0))[0]
        if len(Ss) == 0:
            continue
        # x_p + x(S) >= 1/2 on K: need exact min of (e_p + bits_S).x
        rows = BITS[Ss].copy(); rows[:, p] = 1
        okk = lin_min(rows, lo, hi) >= 0.5
        Ss = Ss[okk]
        if len(Ss) == 0:
            continue
        d = (BITS[Ss & NBR[p]] * c).sum(1)
        val = es[Ss] + (0.5 - xs[Ss]) * d
        for s_, v_ in zip(Ss, val):
            cand.append((v_, int(s_), p))
    cand.sort()
    for v, S, p in cand[:top]:
        if v > 0.02:
            break
        if half_upper(S, p, lo, hi, c, EV, EC) <= 0.02:
            return ('half', (S, p))
    # (S, T) halves
    ok = (amax[PS] <= 0.5) & (amin[PU] >= 0.5) & (amax[PT] > 0)
    idx = np.nonzero(ok)[0]
    if len(idx):
        S_, T_, U_ = PS[idx], PT[idx], PU[idx]
        mu = (0.5 - xs[S_]) / np.maximum(xs[T_], 1e-300)
        val = es[S_] + mu * (es[U_] - es[S_] - es[T_]) + mu ** 2 * es[T_]
        for k in np.argsort(val)[:top]:
            if val[k] > 0.02:
                break
            S, T = int(S_[k]), int(T_[k])
            r = mu_range(S, T, lo, hi)
            if r is not None and st_upper(S, T, lo, hi, EV, EC, r) <= 0.02:
                return ('st', (S, T))
    return None


def in_fundamental(lo, hi):
    if any(hi[0] < lo[j] for j in (1, 2, 3, 4)):
        return False
    return hi[1] >= lo[4]


def split(lo, hi):
    j = int(np.argmax(hi - lo))
    m = (lo[j] + hi[j]) / 2
    h1 = hi.copy(); h1[j] = m
    l2 = lo.copy(); l2[j] = m
    return (lo, h1), (l2, hi)


# ------------------------------------------------------------------ LP mixing of linear bounds
# Each certificate k gives a linear lower bound l_k(x) = vec_k.x + const_k on K with
# l_k(x) >= 0  =>  f(x) <= 1/50.  If sum_k lam_k l_k >= 0 on K (lam >= 0, sum lam = 1) then at
# every x some l_k(x) >= 0. min_K of a linear form a.x is, by LP duality of the greedy,
#   max { nu + lo.r - hi.s : r - s + nu 1 = a, r, s >= 0 },
# so the best lam is found by one LP.
from scipy.optimize import linprog


def linear_forms(lo, hi, c, EV, EC):
    vecs, consts, tags = [], [], []
    for j, m in enumerate(MAXIND):
        vecs.append(IND_ROWS[j]); consts.append(-(0.5 - DELTA)); tags.append(('easy', j))
    pl = lin_min(FOLD_P, lo, hi) - 0.4
    ph = lin_max(FOLD_P, lo, hi) - 0.4
    slope = 0.15 - CF * (pl + ph)
    fv = slope[:, None] * FOLD_P - FOLD_BAD @ EV
    fc = -0.4 * slope + CF * pl * ph - FOLD_BAD @ EC
    for k in range(len(FOLD_TAGS)):
        vecs.append(fv[k]); consts.append(fc[k]); tags.append(('fold', k))
    return vecs, consts, tags


def half_form(S, p, lo, hi, c, EV, EC):
    """(vec, const) with e(y) <= vec.x + const on K for the (S, p) half (as in half_upper)."""
    bS = BITS[S]; bD = BITS[S & NBR[p]]
    vec = np.zeros(n); const = 0.0
    for k, (a, b) in enumerate(E):
        if S >> a & 1 and S >> b & 1:
            vec += EV[k]; const += EC[k]
    ta = -bS; tl = 0.5 - lin_max(bS, lo, hi)[0]; th = 0.5 - lin_min(bS, lo, hi)[0]
    dl = lin_min(bD, lo, hi)[0]; dh = lin_max(bD, lo, hi)[0]
    tc = 0.5 - bS @ c; dc = bD @ c
    e3 = th * dc + dl * tc - th * dl
    e4 = tl * dc + dh * tc - tl * dh
    w3 = 1.0 if e3 < e4 - TIE else (0.0 if e4 < e3 - TIE else 0.5)
    vec += w3 * (th * bD + dl * ta) + (1 - w3) * (tl * bD + dh * ta)
    const += w3 * (dl * 0.5 - th * dl) + (1 - w3) * (dh * 0.5 - tl * dh)
    return vec, const


def feasible_halves(lo, hi):
    amax = lin_max(BITS, lo, hi)
    out = []
    for p in range(n):
        Ss = np.nonzero((amax <= 0.5) & ((MASKS >> p) & 1 == 0))[0]
        if len(Ss) == 0:
            continue
        rows = BITS[Ss].copy(); rows[:, p] = 1
        Ss = Ss[lin_min(rows, lo, hi) >= 0.5]
        out.extend((int(s), p) for s in Ss)
    return out


def mix_check(lo, hi, max_halves=400):
    c = center(lo, hi)
    EV, EC = edge_envs(lo, hi, c)
    vecs, consts, tags = linear_forms(lo, hi, c, EV, EC)
    hv = feasible_halves(lo, hi)
    if len(hv) > max_halves:
        xs, es = subset_tables(c)
        sc = [es[S] + (0.5 - xs[S]) * (BITS[S & NBR[p]] @ c) for S, p in hv]
        hv = [hv[k] for k in np.argsort(sc)[:max_halves]]
    for S, p in hv:
        v, k = half_form(S, p, lo, hi, c, EV, EC)
        vecs.append(-v); consts.append(0.02 - k); tags.append(('half', (S, p)))
    Vm = np.array(vecs); Cm = np.array(consts); K = len(Vm)
    # variables: lam (K), nu, r (n), s (n)
    nv = K + 1 + 2 * n
    cobj = np.zeros(nv)
    cobj[:K] = -Cm; cobj[K] = -1; cobj[K + 1:K + 1 + n] = -lo; cobj[K + 1 + n:] = hi
    A_eq = np.zeros((n + 1, nv)); b_eq = np.zeros(n + 1)
    A_eq[:n, :K] = -Vm.T
    A_eq[:n, K] = 1
    A_eq[:n, K + 1:K + 1 + n] = np.eye(n)
    A_eq[:n, K + 1 + n:] = -np.eye(n)
    A_eq[n, :K] = 1; b_eq[n] = 1
    bounds = [(0, None)] * K + [(None, None)] + [(0, None)] * (2 * n)
    res = linprog(cobj, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if res.status != 0 or -res.fun < 1e-10:
        return None
    lam = res.x[:K]
    sup = [(tags[k], float(lam[k])) for k in np.nonzero(lam > 1e-13)[0]]
    return ('mix', sup)


_check_single = check_box


def check_box(lo, hi, top=6):
    c = _check_single(lo, hi, top)
    if c is not None:
        return c
    return mix_check(lo, hi)
