"""Independent check of the certificates in results.json.

For each entry: build G and the explicit host H (the blow-up of C5 with the given part sizes, on
2n - 1 vertices), check that G is connected with the stated number of edges, that H is
triangle-free, and that there is no injective map V(G) -> V(H) sending edges of G to non-edges of
H. The last check is a SAT instance written directly on the 2n - 1 host vertices (not on the five
parts, as in search.py) and solved with a different solver (Glucose 4). UNSAT means G does not
embed in the complement of H, so G is not good and F(n) <= e(G) - 1 (Lean: not_good_of_host,
F_lt_of_not_good).
"""
import json, sys, itertools
import networkx as nx
from pysat.solvers import Glucose4, Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def blowup_c5(parts):
    H = nx.Graph()
    idx = []
    k = 0
    for p in parts:
        idx.append(list(range(k, k + p)))
        k += p
    H.add_nodes_from(range(k))
    for i in range(5):
        for a in idx[i]:
            for b in idx[(i + 1) % 5]:
                H.add_edge(a, b)
    return H


def embeds_injective(G, H, parts, solver=Glucose4):
    """Injective embedding of G in the complement of H. The host vertices of one part are
    interchangeable, so we may ask that, inside each part, G-vertices with smaller labels go to
    host vertices with smaller labels (symmetry breaking; it keeps at least one embedding if
    any exists)."""
    n, N = G.number_of_nodes(), H.number_of_nodes()
    pool = IDPool()
    x = lambda v, h: pool.id((v, h))
    S = solver()
    for v in range(n):
        S.add_clause([x(v, h) for h in range(N)])
    for h in range(N):
        for c in CardEnc.atmost([x(v, h) for v in range(n)], 1, vpool=pool,
                                encoding=EncType.pairwise).clauses:
            S.add_clause(c)
    k = 0
    for p in parts:
        block = range(k, k + p)
        for u in range(n):
            for v in range(u + 1, n):
                for a in block:
                    for b in block:
                        if b < a:
                            S.add_clause([-x(u, a), -x(v, b)])
        k += p
    for u, v in G.edges():
        for a, b in H.edges():
            S.add_clause([-x(u, a), -x(v, b)])
            S.add_clause([-x(u, b), -x(v, a)])
    r = S.solve()
    S.delete()
    return r


if __name__ == '__main__':
    data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'results.json'))
    solver = Cadical153 if '--cadical' in sys.argv else Glucose4
    only = [int(a[4:]) for a in sys.argv if a.startswith('--n=')]
    if only:
        data = [e for e in data if e['n'] in only]
    ok = True
    for e in data:
        n = e['n']
        G = nx.from_graph6_bytes(e['g6'].encode())
        H = blowup_c5(e['parts'])
        checks = [G.number_of_nodes() == n, nx.is_connected(G), G.number_of_edges() == e['edges'],
                  H.number_of_nodes() == 2 * n - 1, sum(nx.triangles(H).values()) == 0]
        bad = not embeds_injective(G, H, e['parts'], solver)
        good = all(checks) and bad
        ok &= good
        print(f"n={n:2d} e(G)={G.number_of_edges():3d} parts={e['parts']} "
              f"{'not good: F(n) <= ' + str(e['edges'] - 1) if good else 'CHECK FAILED'}")
    sys.exit(0 if ok else 1)
