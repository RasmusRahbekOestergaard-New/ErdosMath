"""Second independent check, without SAT: exhaustive backtracking over all maps
phi : V(G) -> Z/5 with |phi^-1(i)| <= parts[i] such that every edge uv of G has
phi(u) - phi(v) in {0, 2, -2} (mod 5), i.e. lands inside a part or between two parts that are
not adjacent in C5. Such a map exists iff G embeds in the complement of the C5 blow-up.
Prints 'no map' (G is not good) or a map found."""
import json, sys
import networkx as nx

OK = {(a, b) for a in range(5) for b in range(5) if (a - b) % 5 in (0, 2, 3)}


def find_map(G, parts):
    n = G.number_of_nodes()
    # order: greedy, most neighbours already placed first
    order, placed = [], set()
    while len(order) < n:
        v = max((u for u in G.nodes() if u not in placed),
                key=lambda u: (sum(1 for w in G[u] if w in placed), G.degree(u)))
        order.append(v); placed.add(v)
    pos = {v: i for i, v in enumerate(order)}
    back = [[w for w in G[v] if pos[w] < i] for i, v in enumerate(order)]
    phi = {}
    load = [0] * 5
    nodes = [0]

    def rec(i):
        nodes[0] += 1
        if i == n:
            return True
        v = order[i]
        for a in range(5):
            if load[a] >= parts[a]:
                continue
            if all((a, phi[w]) in OK for w in back[i]):
                phi[v] = a; load[a] += 1
                if rec(i + 1):
                    return True
                load[a] -= 1; del phi[v]
        return False

    r = rec(0)
    return (dict(phi) if r else None), nodes[0]


if __name__ == '__main__':
    data = json.load(open(sys.argv[1]))
    only = [int(a[4:]) for a in sys.argv if a.startswith('--n=')]
    for e in data:
        if only and e['n'] not in only:
            continue
        G = nx.from_graph6_bytes(e['g6'].encode())
        assert G.number_of_nodes() == e['n'] and nx.is_connected(G)
        assert G.number_of_edges() == e['edges'] and sum(e['parts']) == 2 * e['n'] - 1
        phi, cnt = find_map(G, e['parts'])
        print(f"n={e['n']:2d} e(G)={G.number_of_edges()} parts={e['parts']} "
              f"{'no map: not good' if phi is None else 'MAP FOUND ' + str(phi)} ({cnt} nodes)",
              flush=True)
