"""Prototype: simplex cells with Bernstein coefficients (README §8, superseded by gbox2.py; floating point only)."""
import numpy as np
from gcert_core import build_certs, n

LEM, FOLD, HALF = build_certs()

def stack(certs, nlin):
    lin = np.array([np.array(c.lin, float).reshape(-1, n) for c in certs]) if nlin else None
    quad = np.array([[np.array(Q, float) for Q in c.quad] for c in certs])
    return lin, quad

L_LIN, L_Q = stack(LEM, True)       # (K, 15, n), (K, 1, n, n)
F_LIN, F_Q = stack(FOLD, False)     # None, (K, 2, n, n)
H_LIN, H_Q = stack(HALF, True)      # (K, 2, n, n), (K, 1, n, n)
TOL = 1e-13

def bern(Qs, V):
    """min Bernstein coefficient of each form: Qs (K, m, n, n), V (k, n) -> (K,)"""
    B = np.einsum('in,kqnm,jm->kqij', V, Qs, V, optimize=True)
    return B.reshape(len(Qs), -1).min(1)

def lin_ok(L, V):
    return (np.einsum('krn,in->kri', L, V) >= -TOL).reshape(len(L), -1).all(1)

def check(V, kinds=('lemma', 'fold', 'half')):
    """Return (kind, index, margin) of a certificate valid on cell V, or None."""
    if 'lemma' in kinds:
        ok = lin_ok(L_LIN, V)
        if ok.any():
            idx = np.nonzero(ok)[0]
            b = bern(L_Q[idx], V)
            j = b.argmax()
            if b[j] >= -TOL:
                return ('lemma', int(idx[j]), float(b[j]))
    if 'fold' in kinds:
        b = bern(F_Q, V)
        j = b.argmax()
        if b[j] >= -TOL:
            return ('fold', int(j), float(b[j]))
    if 'half' in kinds:
        ok = lin_ok(H_LIN, V)
        if ok.any():
            idx = np.nonzero(ok)[0]
            b = bern(H_Q[idx], V)
            j = b.argmax()
            if b[j] >= -TOL:
                return ('half', int(idx[j]), float(b[j]))
    return None

def bisect(V):
    D = ((V[:, None, :] - V[None, :, :]) ** 2).sum(2)
    i, j = np.unravel_index(D.argmax(), D.shape)
    m = (V[i] + V[j]) / 2
    A = V.copy(); A[j] = m
    B = V.copy(); B[i] = m
    return A, B

# ------------------------------------------------ (S, T) halves: S whole, fraction mu of T
from gcert_core import E as EDGES
import itertools
MASKS = np.arange(1 << n)
BITS = ((MASKS[:, None] >> np.arange(n)[None, :]) & 1).astype(float)      # (2048, n)
ADJM = np.zeros((n, n))
for a, b in EDGES:
    ADJM[a, b] = ADJM[b, a] = 1
_S, _T = [], []
for m in range(1 << n):           # m = S | T; enumerate T as nonempty submask, S = m ^ T
    t = m
    while t:
        _S.append(m ^ t); _T.append(t)
        t = (t - 1) & m
PS = np.array(_S); PT = np.array(_T); PU = PS | PT

def subset_tables(X):
    """X: (k, n) points -> xs (k, 2048), es (k, 2048)"""
    Y = BITS[None] * X[:, None, :]
    xs = Y.sum(2)
    es = 0.5 * np.einsum('kmi,ij,kmj->km', Y, ADJM, Y, optimize=True)
    return xs, es

def st_values(X):
    """value e(y) - 1/50 of every (S,T) half at each point (inf where infeasible)."""
    xs, es = subset_tables(X)
    xS, xT = xs[:, PS], xs[:, PT]
    t = 0.5 - xS
    feas = (t >= -1e-12) & (xT - t >= -1e-12) & (xT > 1e-15)
    mu = np.where(feas, t / np.maximum(xT, 1e-300), 0)
    eST = es[:, PU] - es[:, PS] - es[:, PT]
    val = es[:, PS] + mu * eST + mu ** 2 * es[:, PT] - 0.02
    return np.where(feas, val, np.inf), t, xT

def lin(mask):
    return BITS[mask]

def quad_e(mask):
    b = BITS[mask]
    return 0.5 * ADJM * np.outer(b, b) * 1.0

PERMS = list(itertools.permutations(range(4)))

def bern4_min(V, S, T):
    """min degree-4 Bernstein coefficient of
       g4 = x(T)^2 (s^2/50 - e(S)) - t x(T) e(S,T) - t^2 e(T),  t = s/2 - x(S)."""
    bS, bT = BITS[S], BITS[T]
    one = np.ones(n)
    lT = V @ bT; lt = V @ (0.5 * one - bS)
    QS = 0.5 * ADJM * np.outer(bS, bS); QT = 0.5 * ADJM * np.outer(bT, bT)
    QST = 0.5 * ADJM * (np.outer(bS, bT) + np.outer(bT, bS))
    Q0 = np.outer(one, one) / 50 - QS
    m0 = V @ Q0 @ V.T; mST = V @ QST @ V.T; mT = V @ QT @ V.T
    X = np.einsum('a,b,cd->abcd', lT, lT, m0) - np.einsum('a,b,cd->abcd', lt, lT, mST) \
        - np.einsum('a,b,cd->abcd', lt, lt, mT)
    Y = sum(X.transpose(p) for p in PERMS) / 24
    return Y.min()

def st_lin_ok(V, S, T):
    xs = V @ BITS[S]; xt = V @ BITS[T]
    return (0.5 - xs >= -1e-13).all() and (xs + xt - 0.5 >= -1e-13).all() and (xt > 0).any()

def check_st(V, top=8):
    X = np.vstack([V, V.mean(0)])
    val, t, xT = st_values(X)
    worst = val.max(0)               # inf if infeasible at some point
    idx = np.argsort(worst)[:top]
    for k in idx:
        if not np.isfinite(worst[k]):
            break
        S, T = int(PS[k]), int(PT[k])
        if st_lin_ok(V, S, T) and bern4_min(V, S, T) >= -TOL:
            return ('st', (S, T), 0.0)
    return None

def check_all(V):
    c = check(V, kinds=('lemma', 'fold'))
    if c: return c
    c = check_st(V)
    if c: return c
    return check(V, kinds=('half',))

# ------------------------------------------------ LP mixing of degree-2 certificates
from scipy.optimize import linprog
IU = np.triu_indices(n)

def bern_all(Qs, V):
    """Bernstein coefficient vectors (K, 66) of forms Qs (K, n, n) on cell V."""
    B = np.einsum('in,knm,jm->kij', V, Qs, V, optimize=True)
    return B[:, IU[0], IU[1]]

FOLD_P = np.array([[np.array(c.lin, float) for c in []]]) if False else None
# P_i rows of the fold certificates (for the side condition P_i <= 8/15)
from gcert_core import mass_vec, FACES
_fp = []
for c in FOLD:
    f, i = c.data
    _fp.append(np.array(mass_vec(f, i), float) + np.array(mass_vec(f, (i + 2) % 5), float))
FOLD_P = np.array(_fp)

def lp_check(V, extra=None):
    cols = []; tags = []
    ok = lin_ok(L_LIN, V)
    for k in np.nonzero(ok)[0]:
        cols.append(L_Q[k, 0]); tags.append(('lemma', int(k)))
    okf = ((V @ FOLD_P.T) <= 8 / 15 + 1e-13).all(0)
    for k in np.nonzero(okf)[0]:
        cols.append(F_Q[k, 0]); tags.append(('fold', int(k)))
    okh = lin_ok(H_LIN, V)
    for k in np.nonzero(okh)[0]:
        cols.append(H_Q[k, 0]); tags.append(('half', int(k)))
    if not cols:
        return None
    B = bern_all(np.array(cols), V)          # (K, 66)
    K = len(cols)
    # maximise m s.t. B^T lam >= m, sum lam = 1, lam >= 0
    c = np.zeros(K + 1); c[-1] = -1
    A_ub = np.hstack([-B.T, np.ones((B.shape[1], 1))])
    b_ub = np.zeros(B.shape[1])
    A_eq = np.zeros((1, K + 1)); A_eq[0, :K] = 1
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1],
                  bounds=[(0, None)] * K + [(None, None)], method='highs')
    if res.status == 0 and -res.fun >= -TOL:
        lam = res.x[:K]
        sup = [(tags[k], lam[k]) for k in np.nonzero(lam > 1e-12)[0]]
        return ('lp', sup, -res.fun)
    return None

def check_lp_all(V):
    c = check(V, kinds=('lemma', 'fold'))
    if c: return c
    c = check_st(V)
    if c: return c
    return lp_check(V)

# ------------------------------------------------ Maubach bisection (shape-regular)
def maubach(V, k):
    """V: ordered corners x0..xd (d = len(V)-1), tag k in 1..d.
    Bisect edge x0-xk; both children get tag k-1 (or d if k == 1)."""
    d = len(V) - 1
    z = (V[0] + V[k]) / 2
    A = V.copy(); A[k] = z                                   # (x0..x_{k-1}, z, x_{k+1}..xd)
    B = np.vstack([V[1:k + 1], z[None], V[k + 1:]])          # (x1..xk, z, x_{k+1}..xd)
    k2 = k - 1 if k > 1 else d
    return (A, k2), (B, k2)
