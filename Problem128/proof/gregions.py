"""Step 1 of README §8: the exact regions covered by the proved lemmas (Grötzsch graph).

    python3 gregions.py [SAMPLES]

Each region is an explicit semialgebraic set (linear and quadratic inequalities in x):
  EASY  = U_I { x(I) >= 1/2 - 427/10000 }                 I independent      (Lemma E)
  LEMMA = U_{C, sigma} { (F) holds and 3/100 eps* + eps*^2/50 - Bbar >= 0 }  (exists_half_le_strong)
  FOLD  = U_{pi, i} { 3/20 q - (45/160) q^2 - Bad_pi >= 0 },  q = P_i - 2/5  (exists_half_fold)
On their union, f <= 1/50 is proved (Lean for LEMMA and FOLD, paper for EASY). The script
reports volume fractions (uniform samples) and, by hill climbing, the largest f outside the union.
"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'search'))
from gbox2 import IND_ROWS, DELTA, LEMMAS, FOLD_P, FOLD_BAD, CF, E, n
from template_opt import Template

T = Template(n, E)
EAB = np.array(E)


def lemma_g(L, X):
    """(F) feasible mask and g for one lemma certificate at points X (k, n)."""
    feas = (X @ L.rows.T >= 0).all(1)
    g = np.zeros(len(X))
    for j, u in enumerate(L.U):
        g += X[:, u] * (X @ L.beta[j])
    return feas, g


def regions(X):
    easy = (X @ IND_ROWS.T >= 0.5 - DELTA).any(1)
    lem = np.zeros(len(X), bool)
    for L in LEMMAS:
        feas, g = lemma_g(L, X)
        lem |= feas & (g >= 0)
    q = X @ FOLD_P.T - 0.4
    prods = X[:, EAB[:, 0]] * X[:, EAB[:, 1]]
    bad = prods @ FOLD_BAD.T
    fold = (0.15 * q - CF * q * q - bad >= 0).any(1)
    return easy, lem, fold


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = np.random.default_rng(0)
    X = rng.dirichlet(np.ones(n), size=N)
    easy, lem, fold = regions(X)
    print(f'uniform samples: {N}')
    print(f'  EASY  {easy.mean():.4f}')
    print(f'  LEMMA {lem.mean():.4f}')
    print(f'  FOLD  {fold.mean():.4f}')
    rest = ~(easy | lem | fold)
    print(f'  outside the union: {rest.mean():.2e}')
    R = X[rest]
    if len(R):
        fs = np.array([T.f(x)[0] for x in R[:3000]])
        print(f'  max 50f on those samples: {50 * fs.max():.4f}')
        print('  coordinate ranges there: min', np.round(R.min(0), 3), 'max', np.round(R.max(0), 3))
    # adversarial: largest f outside the union
    best = 0
    for trial in range(15):
        while True:
            x = rng.dirichlet(np.ones(n) * rng.choice([1, 3, 10]))
            if not any(r[0] for r in regions(x[None])):
                break
        v = T.f(x)[0]; s = 0.03
        for it in range(1500):
            y = np.clip(x + rng.normal(0, s, n) * (rng.random(n) < 0.4), 0, None); y /= y.sum()
            if any(r[0] for r in regions(y[None])):
                continue
            w = T.f(y)[0]
            if w > v: x, v = y, w
            if it % 300 == 299: s *= 0.6
        best = max(best, v)
    print(f'adversarial max 50f outside the union: {50 * best:.4f}')
