"""Search for sparse connected graphs G on n vertices that are NOT 3-good.

G is not good as soon as it fails to embed in the complement of some triangle-free graph H on
2n - 1 vertices (Lean: Erdos1182.not_good_of_host).  We take H to be a blow-up of a small
triangle-free "core" B with part sizes s (sum 2n - 1).  G embeds in the complement of H iff there
is a map phi : V(G) -> V(B) with at most s_b vertices sent to b, such that no edge of G is sent
to an edge of B.  This is a SAT instance.

Search: random dense connected graph that is bad for (B, s), then greedy edge deletion keeping
connectivity and badness, then edge-swap perturbations.
"""
import itertools, random, sys, json, time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def circulant(m, conn):
    return nx.circulant_graph(m, sorted(set(c % m for c in conn) | set((-c) % m for c in conn)))


def cores():
    C = {}
    C['C5'] = nx.cycle_graph(5)
    for k in range(3, 8):
        C[f'And{k}'] = circulant(3 * k - 1, [j for j in range(1, 3 * k - 1) if j % 3 == 1])
    C['C13_1_5'] = circulant(13, [1, 5])
    C['Petersen'] = nx.petersen_graph()
    # Clebsch graph: Z_2^4, x ~ y iff x xor y in {e1,e2,e3,e4,1111}
    cl = nx.Graph()
    for x in range(16):
        for d in [1, 2, 4, 8, 15]:
            cl.add_edge(x, x ^ d)
    C['Clebsch'] = cl
    C['Grotzsch'] = nx.mycielski_graph(4)
    for name, g in C.items():
        assert not any(nx.triangles(g).values()), name
    return C


def embeds(G, B, s, n):
    """Does G (on range(n)) map to V(B) with capacities s and no edge onto an edge of B?"""
    pool = IDPool()
    m = B.number_of_nodes()
    bn = list(B.nodes())
    x = lambda v, b: pool.id((v, b))
    S = Cadical153()
    for v in range(n):
        S.add_clause([x(v, b) for b in range(m)])
    for b in range(m):
        if s[b] < n:
            enc = CardEnc.atmost([x(v, b) for v in range(n)], bound=s[b], vpool=pool,
                                 encoding=EncType.seqcounter)
            for c in enc.clauses:
                S.add_clause(c)
    badpairs = [(bn.index(a), bn.index(c)) for a, c in B.edges()]
    for (u, v) in G.edges():
        for (a, c) in badpairs:
            S.add_clause([-x(u, a), -x(v, c)])
            S.add_clause([-x(u, c), -x(v, a)])
    r = S.solve()
    S.delete()
    return r


def is_bad(G, B, s, n):
    return not embeds(G, B, s, n)


def greedy_delete(G, B, s, n, rng):
    edges = list(G.edges())
    rng.shuffle(edges)
    changed = True
    while changed:
        changed = False
        edges = list(G.edges())
        rng.shuffle(edges)
        for e in edges:
            G.remove_edge(*e)
            if nx.is_connected(G) and is_bad(G, B, s, n):
                changed = True
            else:
                G.add_edge(*e)
    return G


def sizes(m, N, rng):
    q, r = divmod(N, m)
    s = [q] * m
    for b in rng.sample(range(m), r):
        s[b] += 1
    return s


def run(n, core, B, iters, seed, deg=7):
    rng = random.Random(seed)
    N = 2 * n - 1
    m = B.number_of_nodes()
    best = None
    for it in range(iters):
        s = sizes(m, N, rng)
        # independence number check: host must have alpha < n, else useless
        d = deg
        G = None
        for _ in range(20):
            if (n * d) % 2:
                d += 1
            try:
                G0 = nx.random_regular_graph(min(d, n - 1), n, seed=rng.randrange(10**9))
            except Exception:
                d += 1
                continue
            if nx.is_connected(G0) and is_bad(G0, B, s, n):
                G = G0
                break
            d += 1
            if d >= n - 1:
                break
        if G is None:
            continue
        G = greedy_delete(G, B, s, n, rng)
        # perturbation: swap moves
        for _ in range(60):
            e_out = rng.choice(list(G.edges()))
            non = [(u, v) for u in range(n) for v in range(u + 1, n) if not G.has_edge(u, v)]
            e_in = rng.choice(non)
            G.remove_edge(*e_out); G.add_edge(*e_in)
            if nx.is_connected(G) and is_bad(G, B, s, n):
                G = greedy_delete(G, B, s, n, rng)
            else:
                G.remove_edge(*e_in); G.add_edge(*e_out)
        e = G.number_of_edges()
        if best is None or e < best[0]:
            best = (e, s, sorted(G.edges()))
            print(f'n={n} core={core} it={it} edges={e} s={s}', flush=True)
    return best


if __name__ == '__main__':
    n = int(sys.argv[1]); core = sys.argv[2]; iters = int(sys.argv[3]); seed = int(sys.argv[4])
    B = cores()[core]
    best = run(n, core, B, iters, seed)
    if best:
        out = {'n': n, 'core': core, 'edges': best[0], 'sizes': best[1], 'G': best[2]}
        with open(f'best_{n}_{core}_{seed}.json', 'w') as fh:
            json.dump(out, fh)
        print('BEST', json.dumps(out))
