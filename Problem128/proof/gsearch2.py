"""Search for a polytope-cell certificate that f <= 1/50 on the whole weight simplex of the
Grötzsch graph (README §9). Floating point; the output is re-checked exactly by gverify2.py.

    python3 gsearch2.py OUTDIR [MAXDEPTH] [WORKERS]
    python3 gsearch2.py --refine OLD_TREE OUTDIR MAXDEPTH [WORKERS]   (continue the gap leaves)
    GSPLIT=centre ...   split at the centre of the cell's range instead of halving the box

Tree: a node is a box B = [lo, hi] with dyadic corners; its cell is
K'(B) = B ∩ {sum x = 1} ∩ P_delta ∩ F (see gpoly.py). A node is
  ('E',)        K'(B) = K(B) ∩ P_delta ∩ F is empty (checked exactly with Farkas multipliers),
  ('L', cert)   a certificate holds on K'(B),
  ('S', j, m)   split coordinate j at m (a float in hex, i.e. an exact dyadic rational),
  ('F',)        depth limit reached (a gap in the certificate).
Every x in the simplex has a D5 image in F, and outside P_delta Lemma E applies, so covering
P_delta ∩ F suffices. Output is checked exactly by gverify2.py.
"""
import sys, os, json, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gbox2 import tighten, n
from gpoly import check_cell, Cell, cut_mask

MAXDEPTH = 40


def node_kind(lo, hi, cuts=()):
    t = tighten(lo, hi)
    if t is None:
        return ('E',), None
    c = check_cell(lo, hi, cuts=cuts)
    if c is not None:
        return c, None
    if CUTS and (t[1] - t[0]).max() <= CUT_WIDTH:
        m = cut_mask()
        if m is not None:
            return ('H', int(m)), t
    if SPLIT == 'centre':
        j, m = split_point(*t)
        return ('S', j, m), t
    tl, th = t
    return ('S', int(np.argmax(th - tl))), t


def split_point(tl, th):
    """Coordinate with the widest range inside the cell K' (Lagrangian bounds), split at a
    dyadic point (grid 2^-14) near the middle of that range; any split point is sound."""
    cell = Cell(tl, th)
    I = np.eye(n)
    a = np.maximum(cell.lmin(I), tl)
    b = np.minimum(cell.lmax(I), th)
    j = int(np.argmax(b - a))
    m = np.round((a[j] + b[j]) / 2 * 2 ** 14) / 2 ** 14
    if not (tl[j] < m < th[j]):
        m = (tl[j] + th[j]) / 2
    return j, float(m)


def children(lo, hi, cuts, kind):
    """Children (lo, hi, cuts) of an 'S' (coordinate split) or 'H' (cut x(S) = 1/2) node."""
    if kind[0] == 'H':
        return (lo, hi, cuts + ((kind[1], 1),)), (lo, hi, cuts + ((kind[1], -1),))
    j = kind[1]
    m = kind[2] if len(kind) > 2 else (lo[j] + hi[j]) / 2
    h1 = hi.copy(); h1[j] = m
    l2 = lo.copy(); l2[j] = m
    return (lo, h1, cuts), (l2, hi, cuts)


SPLIT = os.environ.get('GSPLIT', 'mid')    # 'mid': halve the widest side; 'centre': split_point
CUTS = os.environ.get('GCUTS', '1') == '1'  # 'H' cuts along the breakpoints of the best order
CUT_WIDTH = float(os.environ.get('GCUTW', '0.125'))   # ... only in cells at most this wide
_COUNT = [0, time.time()]


def dfs(lo, hi, depth, out, stats, fails, cuts=()):
    _COUNT[0] += 1
    if _COUNT[0] % 50000 == 0:
        print(f'  pid {os.getpid()}: {_COUNT[0]} nodes, {time.time() - _COUNT[1]:.0f}s, stats {stats}', file=sys.stderr, flush=True)
    kind, t = node_kind(lo, hi, cuts)
    if kind[0] in 'SH' and depth >= MAXDEPTH:
        kind = ('F',)
        fails.append((lo.tolist(), hi.tolist(), cuts))
    out.append(kind)
    key = kind[0] if kind[0] != 'L' else kind[1][0]
    stats[key] = stats.get(key, 0) + 1
    if kind[0] in 'SH':
        for c in children(lo, hi, cuts, kind):
            dfs(c[0], c[1], depth + 1, out, stats, fails, c[2])


def frontier(target):
    """Expand the top of the tree serially until there are >= target open subtrees (jobs).
    Returns the top tree as nested lists and the job list."""
    root = {'box': (np.zeros(n), np.ones(n), ()), 'depth': 0}
    open_ = [root]
    while open_ and len(open_) < target:
        open_.sort(key=lambda d: d['depth'])
        nd = open_.pop(0)
        lo, hi, cuts = nd['box']
        kind, t = node_kind(lo, hi, cuts)
        if kind[0] in 'SH' and nd['depth'] >= MAXDEPTH:
            kind = ('F',)
        nd['kind'] = kind
        if kind[0] in 'SH':
            nd['kids'] = [{'box': c, 'depth': nd['depth'] + 1} for c in children(lo, hi, cuts, kind)]
            open_.extend(nd['kids'])
    jobs = []
    for nd in open_:
        nd['job'] = len(jobs)
        jobs.append((nd['box'][0], nd['box'][1], nd['depth'], nd['box'][2]))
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
    k, lo, hi, depth = args[:4]
    cuts = tuple(tuple(c) for c in args[4]) if len(args) > 4 else ()
    out, stats, fails = [], {}, []
    t0 = time.time()
    sys.setrecursionlimit(10000)
    dfs(np.array(lo), np.array(hi), depth, out, stats, fails, cuts)
    return k, out, stats, fails, time.time() - t0


def encode(kind):
    if kind[0] == 'L':
        c = kind[1]
        if c[0] in ('lemma', 'fold', 'easy'):
            return ['L', c[0], int(c[1])]
        if c[0] == 'order':
            return ['L', 'order', [int(v) for v in c[1]]]
        return ['L', c[0], int(c[1][0]), int(c[1][1])]      # 'half' (S, p) or 'st' (S, T)
    if kind[0] == 'H':
        return ['H', int(kind[1])]
    if kind[0] == 'S' and len(kind) > 2:
        return ['S', int(kind[1]), float(kind[2]).hex()]      # exact split point
    return [kind[0]] + [int(v) for v in kind[1:]]


# ------------------------------------------------------------------ refine mode
def refine(old_tree, outdir, workers):
    """Continue every gap leaf ('F') of old_tree down to MAXDEPTH; write the spliced tree."""
    nodes = [json.loads(l) for l in open(old_tree)]
    # replay: boxes and depths of the F leaves, in preorder
    gaps = []
    stack = [(np.zeros(n), np.ones(n), (), 0)]
    pos = 0
    while stack:
        lo, hi, cuts, d = stack.pop()
        nd = nodes[pos]; pos += 1
        if nd[0] in 'SH':
            kind = (nd[0], nd[1], float.fromhex(nd[2])) if len(nd) > 2 else tuple(nd)
            a, b = children(lo, hi, cuts, kind)
            stack.append(b + (d + 1,)); stack.append(a + (d + 1,))
        elif nd[0] == 'F':
            gaps.append((pos - 1, lo, hi, cuts, d))
    print(f'refining {len(gaps)} gap leaves to depth {MAXDEPTH}', flush=True)
    results = {}
    tot = {}
    nfail = 0
    t0 = time.time()
    os.makedirs(outdir, exist_ok=True)
    # checkpoint: every finished gap leaf is appended to parts.jsonl as [index, encoded subtree,
    # stats, number of new gaps]; a restarted run skips the leaves already there
    ckpt = os.path.join(outdir, 'parts.jsonl')
    if os.path.exists(ckpt):
        good = []
        with open(ckpt) as fh:
            for line in fh:
                try:
                    good.append(json.loads(line))
                except json.JSONDecodeError:
                    break                   # torn last line from an interrupted write
        for k, enc, stats, nf in good:
            results[k] = enc
            for a, b in stats.items():
                tot[a] = tot.get(a, 0) + b
            nfail += nf
        with open(ckpt, 'w') as fh:
            for row in good:
                fh.write(json.dumps(row) + '\n')
        print(f'resuming: {len(results)} gap leaves already done', flush=True)
    todo = [(p, lo.tolist(), hi.tolist(), d, cuts) for p, lo, hi, cuts, d in gaps if p not in results]
    with Pool(workers) as pool, open(ckpt, 'a') as ck:
        for i, (k, out, stats, fails, dt) in enumerate(pool.imap_unordered(run_job, todo, chunksize=1)):
            enc = [encode(kk) for kk in out]
            results[k] = enc
            ck.write(json.dumps([k, enc, stats, len(fails)]) + '\n'); ck.flush()
            for a, b in stats.items():
                tot[a] = tot.get(a, 0) + b
            nfail += len(fails)
            if (i + 1) % 200 == 0 or i == len(todo) - 1:
                print(f'[{time.time() - t0:7.0f}s] {len(results)}/{len(gaps)}  new nodes {sum(tot.values())}  {tot}  fails {nfail}', flush=True)
    with open(os.path.join(outdir, 'tree.jsonl'), 'w') as fh:
        for p, nd in enumerate(nodes):
            if p in results:
                for kk in results[p]:
                    fh.write(json.dumps(kk) + '\n')
            else:
                fh.write(json.dumps(nd) + '\n')
    print('done', tot, 'fails', nfail, f'{time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == '--refine':
        MAXDEPTH = int(sys.argv[4])
        refine(sys.argv[2], sys.argv[3], int(sys.argv[5]) if len(sys.argv) > 5 else 4)
        sys.exit(0)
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
                run_job, [(k, lo.tolist(), hi.tolist(), d, cuts) for k, (lo, hi, d, cuts) in enumerate(jobs)])):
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


