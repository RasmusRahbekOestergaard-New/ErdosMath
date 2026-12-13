"""Fraction of the weight simplex covered by a (possibly incomplete) certificate tree.

    python3 gcoverage.py TREE.jsonl [SAMPLES]

Samples uniform weightings, maps each into the D5 fundamental domain F, descends the tree
and reports which kind of leaf contains it. Gap leaves ('F') are the uncovered part.
"""
import sys, os, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'search'))
from gcert_core import AUT, n, E


def to_fundamental(x):
    for g in AUT:
        y = np.empty(n)
        y[list(g)] = x                 # vertex v moves to g(v)
        if y[0] >= y[1:5].max() and y[1] >= y[4]:
            return y
    raise AssertionError


def main(path, N):
    nodes = [json.loads(l) for l in open(path)]
    # end[i] = index after the subtree rooted at i
    end = [0] * len(nodes)
    stack = []
    i = 0
    def subtree_end(i):
        # iterative: count open slots
        need = 1
        j = i
        while need:
            need -= 1
            if nodes[j][0] == 'S':
                need += 2
            j += 1
        return j
    rng = np.random.default_rng(0)
    X = rng.dirichlet(np.ones(n), size=N)
    counts = {}
    gaps = []
    cache = {}
    for x in X:
        y = to_fundamental(x)
        lo, hi = np.zeros(n), np.ones(n)
        k = 0
        while nodes[k][0] == 'S':
            j = nodes[k][1]
            m = (lo[j] + hi[j]) / 2
            if y[j] <= m:
                hi = hi.copy(); hi[j] = m; k = k + 1
            else:
                if k not in cache:
                    cache[k] = subtree_end(k + 1)
                lo = lo.copy(); lo[j] = m; k = cache[k]
        kind = nodes[k][0] if nodes[k][0] != 'L' else 'L:' + nodes[k][1]
        counts[kind] = counts.get(kind, 0) + 1
        if kind == 'F':
            gaps.append(y)
    tot = sum(counts.values())
    print({k: round(v / tot, 5) for k, v in sorted(counts.items())})
    print(f"certified fraction of the simplex: {1 - counts.get('F', 0) / tot:.5f}  (E leaves "
          f"{counts.get('E', 0) / tot:.5f}: should be ~0)")
    if gaps:
        from template_opt import Template
        T = Template(n, E)
        fs = [T.f(g)[0] for g in gaps[:2000]]
        print(f'50f at sampled gap points: max {50 * max(fs):.4f}, median {50 * np.median(fs):.4f}')


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 100000)
