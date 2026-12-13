#!/usr/bin/env python3
"""Cut a compiled Lean project into Prove2Me upload files (Definitions / Theorems / Solutions).

The approach follows Prove2Me's "upload a full project" guide: the declaration graph comes from
ExtractGraph.lean, and every generated file is made by *deleting* declarations from the original
sources ("skeleton subtraction"), never by retyping them.

Usage: generate.py config.json
"""
import json, os, re, sys, collections
from graph import load

cfg = json.load(open(sys.argv[1]))
_base = os.path.dirname(os.path.abspath(sys.argv[1]))
for _k in ('project_dir', 'graph', 'out_dir', 'overrides'):
    if cfg.get(_k) and not os.path.isabs(cfg[_k]): cfg[_k] = os.path.normpath(os.path.join(_base, cfg[_k]))
SRC = cfg['project_dir']                 # directory holding the lakefile
PFX = cfg['prefix']                      # module prefix, e.g. ElliottHalberstam
ROOTS = cfg['roots']                     # fully qualified target theorems
OUT = cfg['out_dir']
DEFPFX = cfg['def_prefix']               # prefix of Definitions bundle names
RENAMES = cfg.get('renames', {})         # non-ASCII-safe names -> platform names
EXTRA_NODES = set(cfg.get('extra_nodes', []))
INLINE_FORCE = set(cfg.get('force_inline', []))

D = load(cfg['graph'])
PREFIX_RE = r'^(open|set_option|omit|include)\b.*\bin\s*$'

def strip_comments_mask(s):
    """Return a copy of s where comments and string literals are replaced by spaces."""
    res = list(s); i = 0; n = len(s); depth = 0
    while i < n:
        if s.startswith('/-', i):
            j = i; d = 0
            while j < n:
                if s.startswith('/-', j): d += 1; j += 2; continue
                if s.startswith('-/', j):
                    d -= 1; j += 2
                    if d == 0: break
                    continue
                j += 1
            for k in range(i, j):
                if res[k] != '\n': res[k] = ' '
            i = j; continue
        if s.startswith('--', i):
            j = s.find('\n', i); j = n if j < 0 else j
            for k in range(i, j): res[k] = ' '
            i = j; continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            for k in range(i, min(j + 1, n)): res[k] = ' '
            i = j + 1; continue
        i += 1
    return ''.join(res)


# ---------------------------------------------------------------- sources
def mod_path(m):
    return os.path.join(SRC, *m.split('.')) + '.lean'

SRC_LINES = {}
def lines_of(m):
    if m not in SRC_LINES:
        SRC_LINES[m] = open(mod_path(m), encoding='utf-8').read().split('\n')
    return SRC_LINES[m]

def imports_of(m):
    out = []
    for l in lines_of(m):
        mm = re.match(r'^import\s+(\S+)', l)
        if mm: out.append(mm.group(1))
    return out

def proj_closure(m):
    seen, st = set(), [m]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x)
        st += [i for i in imports_of(x) if i.startswith(PFX + '.') or i == PFX]
    return seen

def mathlib_imports(mods):
    s = set()
    for m in mods:
        for x in proj_closure(m):
            s |= {i for i in imports_of(x) if not (i.startswith(PFX + '.') or i == PFX)}
    if 'Mathlib' in s: return ['Mathlib']
    return sorted(s)

ALLMODS = sorted({r['module'] for r in D.values()})
def mod_order():
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        for i in imports_of(m):
            if i in ALLMODS: visit(i)
        order.append(m)
    for m in ALLMODS: visit(m)
    return order
MODORDER = mod_order()
MODIDX = {m: i for i, m in enumerate(MODORDER)}

# ---------------------------------------------------------------- renames
def apply_renames(text):
    for old in sorted(RENAMES, key=len, reverse=True):
        new = RENAMES[old]
        text = re.sub(r"(?<![\w'₀-₉!?])" + re.escape(old) + r"(?![\w'₀-₉!?])", new, text)
    return text

def pname(n):
    """Platform name of a declaration."""
    parts = n.split('.')
    parts = [RENAMES.get(p, p) for p in parts]
    return '.'.join(parts)

# ---------------------------------------------------------------- textual dependencies
# rfl-lemmas used by `simp`/`dsimp`, and lemmas used by tactics only for unfolding, leave no
# trace in the proof term; add every project declaration named in the proof text as well.
def _add_text_deps():
    by_short = collections.defaultdict(set)
    for n in D:
        parts = n.split('.')
        for k in range(len(parts)):
            by_short['.'.join(parts[k:])].add(n)
    tok = re.compile(r"[A-Za-z_][\w'₀-₉!?]*(?:\.[A-Za-z_][\w'₀-₉!?]*)*")
    for n, r in D.items():
        if r['startLine'] == 0: continue
        ls = lines_of(r['module'])
        text = strip_comments_mask('\n'.join(ls[r['startLine'] - 1:r['endLine']]))
        found = set()
        for t in set(tok.findall(text)):
            for c in by_short.get(t, ()):
                if c != n and D[c]['module'] in MODIDX and (MODIDX[D[c]['module']], D[c]['startLine']) < (MODIDX[r['module']], r['startLine']):
                    found.add(c)
        r['V'] = r['V'] | found

# ---------------------------------------------------------------- reachability
_add_text_deps()
reach, st = set(), list(ROOTS)
while st:
    n = st.pop()
    if n in reach: continue
    if n not in D: sys.exit(f'unknown declaration {n}')
    reach.add(n); st += D[n]['T'] | D[n]['V']

def L(n): return D[n]['endLine'] - D[n]['startLine'] + 1
def decl_text(n):
    r = D[n]; ls = lines_of(r['module'])
    return '\n'.join(ls[r['startLine'] - 1:r['endLine']])

def has_simp_attr(n):
    t = decl_text(n)
    head = t.split('theorem', 1)[0] if 'theorem' in t else ''
    return bool(re.search(r'@\[[^\]]*\bsimp\b', head))

# ---------------------------------------------------------------- classification
defmat = {n for n in reach if D[n]['kind'] != 'theorem'}
# theorems carrying @[simp] travel with the definitions (their attribute must stay global)
embedded = {n for n in reach if D[n]['kind'] == 'theorem' and has_simp_attr(n)}
grow = True
while grow:  # a def-embedded theorem's proof may use other theorems: embed those too
    grow = False
    for n in list(embedded | defmat):
        for d in D[n]['T'] | D[n]['V']:
            if D[d]['kind'] == 'theorem' and d not in embedded:
                embedded.add(d); grow = True
bundled = defmat | embedded
thms = {n for n in reach if n not in bundled}

users = collections.defaultdict(set)
for n in reach:
    for d in D[n]['V'] | D[n]['T']:
        users[d].add(n)

nodes = set(ROOTS) | {n for n in thms if L(n) > 40} | (EXTRA_NODES & thms)
def signal(n):
    if D[n]['hasDoc']: return True
    if any(D[u]['module'] != D[n]['module'] for u in users[n]): return True
    if len(users[n] & nodes) >= 2: return True
    return False
changed = True
while changed:
    changed = False
    for n in thms - nodes:
        if 10 < L(n) <= 40 and n not in INLINE_FORCE and signal(n):
            nodes.add(n); changed = True
inline = thms - nodes

def slug(n): return pname(n).replace('.', '_')

# ---------------------------------------------------------------- context scanning
OPEN_RE = re.compile(r'^(open\b.*|variable\b.*|set_option\b.*|local notation\b.*|local infix.*|attribute \[local.*)$')

def context_at(m, line_no):
    """Top-level scope commands in force just before line `line_no` (1-based) of module m.
    Returns (namespaces, commands) where commands are open/variable/... lines (text)."""
    ls = lines_of(m)
    stack = [('root', None, [])]   # (kind, name, commands)
    i = 0
    while i < line_no - 1:
        l = ls[i]
        mm_ns = re.match(r'^namespace\s+(\S+)', l)
        mm_sec = re.match(r'^(noncomputable\s+)?section\b\s*(\S*)', l)
        mm_end = re.match(r'^end\b\s*(\S*)', l)
        if mm_ns:
            stack.append(('ns', mm_ns.group(1), []))
        elif mm_sec:
            stack.append(('sec', mm_sec.group(2), []))
        elif mm_end:
            stack.pop()
        elif OPEN_RE.match(l) and not l.rstrip().endswith(' in'):
            # a multi-line variable command continues on indented lines
            cmd = [l]
            j = i + 1
            while j < len(ls) and ls[j].startswith('  ') and l.startswith('variable'):
                cmd.append(ls[j]); j += 1
            stack[-1][2].append('\n'.join(cmd))
            i = j - 1
        i += 1
    namespaces = []
    for k, nm, _ in stack:
        if k == 'ns': namespaces += nm.split('.')
    cmds = []
    for k, nm, cs in stack:
        if k == 'ns':
            pass
        cmds.append((k, nm, cs))
    return namespaces, cmds

def prefix_lines(n):
    """`open ... in` / `set_option ... in` lines directly above the declaration."""
    r = D[n]; ls = lines_of(r['module'])
    out = []; i = r['startLine'] - 2
    while i >= 0 and re.match(PREFIX_RE, ls[i]):
        out.insert(0, ls[i]); i -= 1
    return out

def flat_context(n):
    """Commands to recreate n's scope outside of any namespace (namespaces become `open`)."""
    nss, stack = context_at(D[n]['module'], D[n]['startLine'])
    out = []
    acc = []
    for k, nm, cs in stack:
        if k == 'ns':
            acc += nm.split('.')
            out.append('open ' + '.'.join(acc))
        for c in cs:
            if c.startswith('open') and acc:
                # inside a namespace, `open X` may refer to `NS.X`; keep text, Lean resolves
                # relative to the opened namespace too since NS is opened just above
                out.append(c)
            else:
                out.append(c)
    return nss, out

# ---------------------------------------------------------------- header / body split
OPENB, CLOSEB = '([{⟨⦃', ')]}⟩⦄'
def split_decl(text):
    """Split declaration text into (modifiers, keyword, name, header, body) where
    header is the binders and type and body is everything after the top-level `:=`."""
    masked = strip_comments_mask(text)
    m = re.search(r'(^|\n|\s)(theorem|lemma|noncomputable def|def|abbrev)\s+(\S+)', masked)
    if not m: raise ValueError('no keyword in\n' + text)
    kw_start = m.start(2); name_end = m.end(3)
    depth = 0; i = name_end
    while i < len(masked):
        c = masked[i]
        if c in OPENB: depth += 1
        elif c in CLOSEB: depth -= 1
        elif depth == 0 and masked.startswith(':=', i):
            return (text[:kw_start], m.group(2), m.group(3), text[name_end:i].rstrip(), text[i + 2:])
        i += 1
    raise ValueError('no := in\n' + text)

def strip_doc(mods):
    """Drop docstrings and attributes from a modifier prefix."""
    s = re.sub(r'/--.*?-/', '', mods, flags=re.S)
    s = re.sub(r'@\[[^\]]*\]', '', s)
    return s.strip()

# ---------------------------------------------------------------- skeleton subtraction
def skeleton(m, keep, body_sorry=()):
    """Module m with every declaration not in `keep` deleted (with its `... in` prefixes).
    Imports and the header comment are removed."""
    ls = lines_of(m)
    drop = [False] * len(ls)
    for n, r in D.items():
        if r['module'] != m or n in keep: continue
        for k in range(r['startLine'] - 1, r['endLine']): drop[k] = True
        i = r['startLine'] - 2
        while i >= 0 and re.match(PREFIX_RE, ls[i]):
            drop[i] = True; i -= 1
    # imports and leading comments / module docs
    i = 0
    while i < len(ls):
        l = ls[i]
        if l.startswith('import ') or l.strip() == '':
            drop[i] = True; i += 1; continue
        if l.startswith('/-'):
            j = i
            while j < len(ls) and '-/' not in ls[j][(2 if j == i else 0):]:
                j += 1
            for k in range(i, j + 1): drop[k] = True
            i = j + 1; continue
        break
    # module-level doc blocks `/-! ... -/` anywhere: drop (pure documentation)
    i = 0
    while i < len(ls):
        if ls[i].startswith('/-!'):
            j = i
            while '-/' not in ls[j][(3 if j == i else 0):]: j += 1
            for k in range(i, j + 1): drop[k] = True
            i = j + 1
        else: i += 1
    out = [l for l, d in zip(ls, drop) if not d]
    text = '\n'.join(out)
    text = re.sub(r'\n{3,}', '\n\n', text).strip() + '\n'
    return text

# ---------------------------------------------------------------- definitions bundles
def_mods = sorted({D[n]['module'] for n in bundled}, key=MODIDX.get)
def bundle_name(m): return DEFPFX + '_' + m.split('.')[-1]
def bundle_of(n): return bundle_name(D[n]['module'])

def def_deps_of(names):
    s = set()
    for n in names:
        for d in D[n]['T'] | D[n]['V']:
            if d in bundled: s.add(bundle_of(d))
    return s

files = {}
meta = {'definitions': [], 'theorems': [], 'solutions': []}
for m in def_mods:
    keep = {n for n in bundled if D[n]['module'] == m}
    deps = sorted(def_deps_of(keep) - {bundle_name(m)}, key=lambda b: MODIDX[PFX + '.' + b[len(DEFPFX) + 1:]])
    imps = mathlib_imports([m]) + ['Definitions.Def_' + b for b in deps]
    body = skeleton(m, keep)
    text = '\n'.join('import ' + i for i in imps) + '\n\n' + body
    files[f'Definitions/Def_{bundle_name(m)}.lean'] = apply_renames(text)
    meta['definitions'].append({'definition_name': bundle_name(m), 'module': m,
        'declarations': sorted(pname(n) for n in keep), 'imports_definitions': deps,
        'lines': [D[n]['startLine'] for n in sorted(keep)]})

# ---------------------------------------------------------------- theorems and solutions
def inline_closure(n):
    H, st = set(), list(D[n]['V'])
    while st:
        d = st.pop()
        if d in inline and d not in H:
            H.add(d); st += list(D[d]['V'] | D[d]['T'])
    return H

def node_and_def_deps(names):
    ns, bs = set(), set()
    for n in names:
        for d in D[n]['T'] | D[n]['V']:
            if d in nodes: ns.add(d)
            elif d in bundled: bs.add(bundle_of(d))
    return ns, bs

def statement_parts(n):
    mods, kw, name, header, body = split_decl(decl_text(n))
    return mods, header, body

for n in sorted(nodes, key=lambda n: (MODIDX[D[n]['module']], D[n]['startLine'])):
    m = D[n]['module']
    nss, ctx = flat_context(n)
    pre = prefix_lines(n)
    pre_open = [re.sub(r'\s+in\s*$', '', p) for p in pre if p.startswith('open')]
    pre_set = [p for p in pre if p.startswith('set_option')]
    pre_vars = [p for p in pre if p.startswith(('omit', 'include'))]
    mods, header, body = statement_parts(n)
    _, tb = node_and_def_deps([n])  # statement only needs its type's definitions
    tdefs = sorted({bundle_of(d) for d in D[n]['T'] if d in bundled})
    stmt_imps = mathlib_imports([m]) + ['Definitions.Def_' + b for b in tdefs]
    ctx_lines = [c for c in ctx if not c.startswith('set_option') or True]
    ns_opens = {'open ' + '.'.join(nss[:k]) for k in range(1, len(nss) + 1)}
    stub_ctx = [c for c in ctx_lines if c not in ns_opens]
    preamble = '\n'.join('import ' + i for i in stmt_imps) + '\n\n' + '\n'.join(stub_ctx + pre_open + pre_vars) + '\n'
    full = pname(n)
    formal = f'theorem {full}{header} := by sorry'
    preamble = apply_renames(preamble); formal = apply_renames(formal)
    files[f'Theorems/Thm_{slug(n)}.lean'] = preamble + '\n' + formal + '\n'

    H = inline_closure(n)
    nd, bd = node_and_def_deps(H | {n})
    nd.discard(n)
    sol_imps = mathlib_imports({m} | {D[h]['module'] for h in H}) + \
        ['Definitions.Def_' + b for b in sorted(bd | set(tdefs))] + \
        ['Theorems.Thm_' + slug(d) for d in sorted(nd, key=lambda d: (MODIDX[D[d]['module']], D[d]['startLine']))]
    parts = ['\n'.join('import ' + i for i in sol_imps), '']
    for hm in sorted({D[h]['module'] for h in H}, key=MODIDX.get):
        keep = {h for h in H if D[h]['module'] == hm}
        parts.append('section\n' + skeleton(hm, keep) + 'end\n')
    has_proj = bool(H or nd or bd or tdefs)
    parts.append('\n'.join((ctx_lines if has_proj else stub_ctx) + pre_open))
    ns = '.'.join(nss) if has_proj else ''
    sol = '\n'.join(pre_set + pre_vars + ([f'open {ns} in'] if ns else []) + [f'theorem solution{header} :=' + body])
    parts.append(sol)
    stext = apply_renames('\n'.join(parts).rstrip() + '\n')
    files[f'Solutions/Sol_{slug(n)}.lean'] = stext
    meta['theorems'].append({'theorem_name': full, 'slug': slug(n), 'module': m,
        'source_lines': [D[n]['startLine'], D[n]['endLine']], 'is_root': n in ROOTS,
        'has_doc': D[n]['hasDoc'], 'docstring': re.findall(r'/--(.*?)-/', mods, flags=re.S)[:1],
        'statement_definitions': tdefs, 'proof_imports_theorems': [pname(d) for d in nd],
        'inlined_helpers': sorted(pname(h) for h in H)})

# ---------------------------------------------------------------- write
for p, t in files.items():
    fp = os.path.join(OUT, p); os.makedirs(os.path.dirname(fp), exist_ok=True)
    open(fp, 'w', encoding='utf-8').write(t)
json.dump(meta, open(os.path.join(OUT, 'plan.json'), 'w'), indent=1, ensure_ascii=False)
print(f'reachable {len(reach)}: {len(defmat)} defs, {len(embedded)} def-embedded theorems, '
      f'{len(nodes)} nodes, {len(inline)} inlined helpers; {len(def_mods)} definition bundles')
