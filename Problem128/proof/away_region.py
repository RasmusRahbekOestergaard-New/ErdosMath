"""Numerical study of the Grotzsch graph away from the C5 faces (README section 6).

    python3 away_region.py margin DELTA    largest f when every induced C5 carries <= 1-DELTA of the weight
    python3 away_region.py foldcover       largest f where no fold bound (section 6) reaches 1/50
    python3 away_region.py leftover        size and shape of the region no fold bound covers

All of this is numerical (random starts + hill climbing); none of it is a proof."""
import sys, itertools, numpy as np
sys.path.insert(0, '../search')
from template_opt import Template

E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)] + \
    [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]
n = 11
T = Template(n, E)
A = T.A

def induced_c5():
    out = []
    for S in itertools.combinations(range(n), 5):
        sub = A[np.ix_(S, S)]
        if sub.sum() == 10 and (sub.sum(1) == 2).all():
            c = [0]
            while len(c) < 5:
                c.append(next(j for j in range(5) if sub[c[-1], j] and j not in c))
            out.append([S[j] for j in c])
    return out

FACES = induced_c5()

# fold maps consistent with an induced C5: cycle vertices fixed, every other vertex sent to a
# position whose two cycle-neighbours contain all of its neighbours on the cycle
MAPS = set()
for C in FACES:
    pos = {v: k for k, v in enumerate(C)}
    opts = []
    for v in range(n):
        if v in pos:
            opts.append([pos[v]]); continue
        S = [pos[u] for u in C if A[v, u]]
        opts.append([k for k in range(5) if all((j - k) % 5 in (1, 4) for j in S)])
    MAPS.update(itertools.product(*opts))
MAPS = sorted(MAPS)
POS = np.zeros((len(MAPS), 5, n)); BAD = np.zeros((len(MAPS), n, n))
for k, m in enumerate(MAPS):
    for v in range(n): POS[k, m[v], v] = 1
    for a, b in E:
        if (m[a] - m[b]) % 5 not in (1, 4): BAD[k, a, b] = 1

def fold_bound(x):
    """min over fold maps of psi(max_i P_i) + weight of bad edges (fold lemma, section 6)."""
    mm = POS @ x; P = mm + np.roll(mm, -2, axis=1); Pm = P.max(1)
    psi = np.where(Pm < 0.5, (Pm / 2) * (0.5 - Pm), 0.0)
    return (psi + np.einsum('kab,a,b->k', BAD, x, x)).min()

FACEMAT = np.zeros((len(FACES), n))
for k, C in enumerate(FACES): FACEMAT[k, C] = 1

def climb(rng, ok, trials=30, steps=2500):
    best, bx = 0, None
    for _ in range(trials):
        while True:
            x = rng.dirichlet(np.ones(n) * rng.choice([0.3, 1, 3]))
            if ok(x): break
        v = T.f(x)[0]; s = 0.05
        for it in range(steps):
            y = np.clip(x + rng.normal(0, s, n) * (rng.random(n) < 0.4), 0, None); y /= y.sum()
            if not ok(y): continue
            w = T.f(y)[0]
            if w > v: x, v = y, w
            if it % 500 == 499: s *= 0.6
        if v > best: best, bx = v, x
    return best, bx

if __name__ == '__main__':
    rng = np.random.default_rng(0)
    print(f'{len(FACES)} induced C5, {len(MAPS)} fold maps', flush=True)
    if sys.argv[1] == 'margin':
        d = float(sys.argv[2])
        v, x = climb(rng, lambda x: 1 - (FACEMAT @ x).max() >= d)
        print(f'every C5 carries <= {1 - d:.2f}: max 50f ~ {50 * v:.4f} at {np.round(x, 3)}')
    elif sys.argv[1] == 'foldcover':
        v, x = climb(rng, lambda x: fold_bound(x) > 0.02)
        print(f'no fold bound <= 1/50: max 50f ~ {50 * v:.4f} at {np.round(x, 3)}')
    elif sys.argv[1] == 'leftover':
        X = rng.dirichlet(np.ones(n), size=400000)
        mm = np.einsum('kjn,sn->skj', POS, X); P = mm + np.roll(mm, -2, axis=2); Pm = P.max(2)
        fb = (np.where(Pm < 0.5, (Pm / 2) * (0.5 - Pm), 0.0) + np.einsum('kab,sa,sb->sk', BAD, X, X)).min(1)
        L = X[fb > 0.02]
        print(f'fraction of the simplex not covered by fold bounds: {len(L) / len(X):.2e}')
        if len(L):
            print('coordinate ranges there: min', np.round(L.min(0), 3), ' max', np.round(L.max(0), 3))
            print('max 50f on these samples:', round(50 * max(T.f(x)[0] for x in L), 4))
