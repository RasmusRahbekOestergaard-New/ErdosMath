"""Search for a box-cell certificate that f <= 1/50 on the whole weight simplex of the
Grötzsch graph (README §8). Floating point; the output is re-checked exactly by gverify.py.

    python3 gsearch.py OUTDIR [MAXDEPTH] [WORKERS]

Tree: a node is a dyadic box B = [lo, hi] (not tightened; the certificate is checked on the
tightened slice K(B) = B ∩ {sum x = 1}, which is the same set). A node is
  ('E',)        K(B) is empty, or misses the D5 fundamental domain F,
  ('L', cert)   a certificate holds on K(B),
  ('S', j)      split at the midpoint of coordinate j,
  ('F',)        depth limit reached (a gap in the certificate).
Every x in the simplex has a D5 image in F, so covering F ∩ simplex suffices.
"""
import sys, os, json, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gbox2 import tighten, in_fundamental, n
from gbox2 import _check_single as check_box

MAXDEPTH = 40


def node_kind(lo, hi):
    t = tighten(lo, hi)
    if t is None or not in_fundamental(*t):
        return ('E',), None
    c = check_box(*t)
    if c is not None:
        return ('L', c), None
    tl, th = t
    j = int(np.argmax(th - tl))
    return ('S', j), t


def children(lo, hi, j):
    m = (lo[j] + hi[j]) / 2
    h1 = hi.copy(); h1[j] = m
    l2 = lo.copy(); l2[j] = m
    return (lo, h1), (l2, hi)


_COUNT = [0, time.time()]


def dfs(lo, hi, depth, out, stats, fails):
    _COUNT[0] += 1
    if _COUNT[0] % 50000 == 0:
        print(f'  pid {os.getpid()}: {_COUNT[0]} nodes, {time.time() - _COUNT[1]:.0f}s, stats {stats}', file=sys.stderr, flush=True)
    kind, t = node_kind(lo, hi)
    if kind[0] == 'S' and depth >= MAXDEPTH:
        kind = ('F',)
        fails.append((lo.tolist(), hi.tolist()))
    out.append(kind)
    stats[kind[0] if kind[0] != 'L' else kind[1][0]] = stats.get(kind[0] if kind[0] != 'L' else kind[1][0], 0) + 1
    if kind[0] == 'S':
        for c in children(lo, hi, kind[1]):
            dfs(c[0], c[1], depth + 1, out, stats, fails)


def frontier(target):
    """Expand the top of the tree serially until there are >= target open subtrees (jobs).
    Returns the top tree as nested lists and the job list."""
    root = {'box': (np.zeros(n), np.ones(n)), 'depth': 0}
    open_ = [root]
    while open_ and len(open_) < target:
        open_.sort(key=lambda d: d['depth'])
        nd = open_.pop(0)
        lo, hi = nd['box']
        kind, t = node_kind(lo, hi)
        if kind[0] == 'S' and nd['depth'] >= MAXDEPTH:
            kind = ('F',)
        nd['kind'] = kind
        if kind[0] == 'S':
            nd['kids'] = [{'box': c, 'depth': nd['depth'] + 1} for c in children(lo, hi, kind[1])]
            open_.extend(nd['kids'])
    jobs = []
    for nd in open_:
        nd['job'] = len(jobs)
        jobs.append((nd['box'][0], nd['box'][1], nd['depth']))
    return root, jobs


def flatten(nd, results, fh):
    if 'job' in nd:
        for kk in results[nd['job']]:
            fh.write(json.dumps(encode(kk)) + '\n')
        return
    fh.write(json.dumps(encode(nd['kind'])) + '\n')
    for c in nd.get('kids', []):
        flatten(c, results, fh)


def run_job(args):
    k, lo, hi, depth = args
    out, stats, fails = [], {}, []
    t0 = time.time()
    sys.setrecursionlimit(10000)
    dfs(np.array(lo), np.array(hi), depth, out, stats, fails)
    return k, out, stats, fails, time.time() - t0


def encode(kind):
    if kind[0] == 'L':
        c = kind[1]
        if c[0] in ('lemma', 'fold', 'easy'):
            return ['L', c[0], int(c[1])]
        return ['L', c[0], int(c[1][0]), int(c[1][1])]      # 'half' (S, p) or 'st' (S, T)
    return [kind[0]] + [int(v) for v in kind[1:]]


if __name__ == '__main__':
    outdir = sys.argv[1]
    if len(sys.argv) > 2:
        MAXDEPTH = int(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    top, jobs = frontier(400)
    print(f'top: {len(jobs)} jobs ({time.time() - t0:.0f}s)', flush=True)
    results = {}
    tot = {}
    nfail = 0
    with Pool(workers) as pool:
        for i, (k, out, stats, fails, dt) in enumerate(pool.imap_unordered(
                run_job, [(k, lo.tolist(), hi.tolist(), d) for k, (lo, hi, d) in enumerate(jobs)])):
            results[k] = out
            for a, b in stats.items():
                tot[a] = tot.get(a, 0) + b
            nfail += len(fails)
            if fails:
                with open(os.path.join(outdir, 'fails.jsonl'), 'a') as fh:
                    for f in fails:
                        fh.write(json.dumps(f) + '\n')
            if i % 20 == 0 or i == len(jobs) - 1:
                print(f'[{time.time() - t0:7.0f}s] job {i + 1}/{len(jobs)}  nodes {sum(tot.values())}  {tot}  fails {nfail}', flush=True)
    with open(os.path.join(outdir, 'tree.jsonl'), 'w') as fh:
        flatten(top, results, fh)
    print('done', tot, 'fails', nfail, f'{time.time() - t0:.0f}s', flush=True)
