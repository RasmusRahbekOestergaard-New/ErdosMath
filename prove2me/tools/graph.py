"""Load an ExtractGraph.lean dump and resolve auxiliary constants to their source declarations."""
import json, sys

def load(path):
    rows = {}
    for l in open(path):
        r = json.loads(l); rows[r['name']] = r
    ranged = {n for n, r in rows.items() if r['startLine'] > 0}
    # declarations whose source range lies inside another one's (structure fields, recursors,
    # constructors, ...) belong to the enclosing declaration
    owner = {}
    bymod = {}
    for n in ranged: bymod.setdefault(rows[n]['module'], []).append(n)
    for m, ns in bymod.items():
        # outermost first: earliest start, then latest end, then inductive before others, then shortest name
        ns.sort(key=lambda n: (rows[n]['startLine'], -rows[n]['endLine'], rows[n]['kind'] != 'inductive', len(n)))
        tops = []
        for n in ns:
            r = rows[n]
            t = next((t for t in reversed(tops) if rows[t]['startLine'] <= r['startLine'] and r['endLine'] <= rows[t]['endLine']), None)
            if t is None: tops.append(n)
            else: owner[n] = t
    ranged -= set(owner)
    def root(n):
        if n in owner: return owner[n]
        # nearest ranged prefix of n (by name components)
        if n in ranged: return n
        parts = n.split('.')
        for k in range(len(parts) - 1, 0, -1):
            p = '.'.join(parts[:k])
            if p in ranged: return p
        return None
    cache = {}
    def deps(n, field, seen=None):
        """Ranged declarations used by n's type/value, looking through n's own auxiliaries."""
        out = set(); stack = [n]; seen = {n}
        while stack:
            m = stack.pop()
            r = rows.get(m)
            if r is None: continue
            fs = [field] if m == n else ['typeDeps', 'valueDeps']
            for f in fs:
                for d in r[f]:
                    rd = root(d)
                    if rd is None or rd == n:
                        if d not in seen and d in rows:
                            seen.add(d); stack.append(d)
                    else:
                        out.add(rd)
        return out
    decls = {}
    for n in ranged:
        r = dict(rows[n])
        r['T'] = deps(n, 'typeDeps'); r['V'] = deps(n, 'valueDeps') - {n}
        decls[n] = r
    return decls
