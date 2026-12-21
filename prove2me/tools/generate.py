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

# Several projects (e.g. ThreePrimes on top of ElliottHalberstam): prefix -> project directory.
PROJS = {PFX: SRC}
for _p, _d in cfg.get('prefixes', {}).items():
    PROJS[_p] = _d if os.path.isabs(_d) else os.path.normpath(os.path.join(_base, _d))
def is_proj(i): return any(i == p or i.startswith(p + '.') for p in PROJS)

# Items already on Prove2Me from earlier packages ("published"): they are imported, not regenerated.
PUB_BUNDLE_DECLS, PUB_BUNDLE_MOD, PUB_BUNDLE_DEPS, PUB_NODES, PUB_DIRS = {}, {}, {}, set(), []
for _pk in cfg.get('published', []):
    _pk = _pk if os.path.isabs(_pk) else os.path.normpath(os.path.join(_base, _pk))
    _pc = json.load(open(os.path.join(_pk, 'config.json')))
    _out = _pc['out_dir'] if os.path.isabs(_pc['out_dir']) else os.path.normpath(os.path.join(_pk, _pc['out_dir']))
    _plan = json.load(open(os.path.join(_out, 'plan.json')))
    PUB_DIRS.append(_out)
    for b in _plan['definitions']:
        PUB_BUNDLE_DECLS[b['definition_name']] = set(b['declarations'])
        PUB_BUNDLE_MOD[b['definition_name']] = b['module']
        PUB_BUNDLE_DEPS[b['definition_name']] = b['imports_definitions']
    PUB_NODES |= {t['theorem_name'] for t in _plan['theorems']}
PUB_DECL_BUNDLE = {d: b for b, ds in PUB_BUNDLE_DECLS.items() for d in ds}

# Prove2Me accepts only plain ASCII names: rename every name component that is not.
GREEK = {'α': 'alpha', 'β': 'beta', 'γ': 'gamma', 'δ': 'delta', 'ε': 'eps', 'ζ': 'zeta', 'η': 'eta',
         'θ': 'theta', 'ι': 'iota', 'κ': 'kappa', 'λ': 'lam', 'μ': 'mu', 'ν': 'nu', 'ξ': 'xi', 'π': 'pi',
         'ρ': 'rho', 'σ': 'sigma', 'τ': 'tau', 'φ': 'phi', 'χ': 'chi', 'ψ': 'psi', 'ω': 'omega',
         'Γ': 'Gamma', 'Δ': 'Delta', 'Θ': 'Theta', 'Λ': 'Lambda', 'Π': 'Pi', 'Σ': 'Sigma', 'Φ': 'Phi',
         'Ψ': 'Psi', 'Ω': 'Omega', '𝔅': 'frakB', '𝒮': 'calS', "'": '_prime'}
SUB = str.maketrans('₀₁₂₃₄₅₆₇₈₉', '0123456789')
def ascii_component(c):
    out = c.translate(SUB)
    for a, b in GREEK.items(): out = out.replace(a, b)
    return out
if cfg.get('auto_ascii'):
    comps = {c for n in D for c in n.split('.')}
    for c in sorted(comps):
        if c in RENAMES or re.fullmatch(r'[A-Za-z0-9_]+', c): continue
        a = ascii_component(c)
        if not re.fullmatch(r'[A-Za-z0-9_]+', a): sys.exit(f'cannot make {c!r} ASCII')
        if a in comps: sys.exit(f'renaming {c!r} to {a!r} would clash')
        RENAMES[c] = a
    json.dump(RENAMES, open(os.path.join(OUT, 'renames.json'), 'w') if os.makedirs(OUT, exist_ok=True) is None else None, indent=1, ensure_ascii=False)
PREFIX_RE = r'^(open|set_option|omit|include|variable)\b.*\bin\s*$'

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
    return os.path.join(PROJS[m.split('.')[0]], *m.split('.')) + '.lean'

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
        st += [i for i in imports_of(x) if is_proj(i)]
    return seen

def mathlib_imports(mods):
    s = set()
    for m in mods:
        for x in proj_closure(m):
            s |= {i for i in imports_of(x) if not is_proj(i)}
    # Prove2Me modules (Definitions.*, Theorems.*) that the source imports are kept next to Mathlib
    if 'Mathlib' in s: return ['Mathlib'] + sorted(i for i in s if i.split('.')[0] in ('Definitions', 'Theorems'))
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
            cands = [c for c in by_short.get(t, ()) if c != n and D[c]['module'] in MODIDX and
                     (MODIDX[D[c]['module']], D[c]['startLine']) < (MODIDX[r['module']], r['startLine'])]
            if len(cands) > 1:
                # a short name that exists in several namespaces: keep the one(s) nearest to n's own
                def shared(c):
                    a, b = c.split('.')[:-1], n.split('.')[:-1]; k = 0
                    while k < min(len(a), len(b)) and a[k] == b[k]: k += 1
                    return k
                best = max(shared(c) for c in cands)
                cands = [c for c in cands if shared(c) == best]
            found |= set(cands)
        r['V'] = r['V'] | found

# ---------------------------------------------------------------- reachability
_add_text_deps()
def is_pub(n): return pname(n) in PUB_DECL_BUNDLE or pname(n) in PUB_NODES
reach, st = set(), list(ROOTS)
while st:
    n = st.pop()
    if n in reach: continue
    if n not in D: sys.exit(f'unknown declaration {n}')
    reach.add(n)
    if pname(n) in PUB_DECL_BUNDLE: continue           # provided by a published bundle
    st += D[n]['T'] if pname(n) in PUB_NODES else D[n]['T'] | D[n]['V']

def L(n): return D[n]['endLine'] - D[n]['startLine'] + 1
def decl_text(n):
    r = D[n]; ls = lines_of(r['module'])
    return '\n'.join(ls[r['startLine'] - 1:r['endLine']])

def has_simp_attr(n):
    t = decl_text(n)
    head = t.split('theorem', 1)[0] if 'theorem' in t else ''
    return bool(re.search(r'@\[[^\]]*\bsimp\b', head))

# `simp` lemmas proved by `rfl` leave no trace in the proofs that use them: keep every @[simp]
# declaration of a module that is used at all (it goes into that module's definition bundle).
_mods = {D[n]['module'] for n in reach}
st = [n for n in D if D[n]['module'] in _mods and n not in reach and has_simp_attr(n)]
while st:
    n = st.pop()
    if n in reach: continue
    reach.add(n)
    if not is_pub(n): st += D[n]['T'] | D[n]['V']

# ---------------------------------------------------------------- classification
# Definitions that some reachable statement needs (directly or through other definitions) are
# uploaded as Definitions. Definitions used only inside proofs are copied into the solutions that
# use them, like inlined helper lemmas, so that their proofs need not live in a definition bundle.
_need, _st = set(), [d for n in reach if D[n]['kind'] == 'theorem' for d in D[n]['T']]
while _st:
    n = _st.pop()
    if n in _need: continue
    _need.add(n)
    if pname(n) not in PUB_DECL_BUNDLE: _st += list(D[n]['T'] | D[n]['V'])
defmat = {n for n in reach if D[n]['kind'] != 'theorem' and n in _need}
proof_defs = {n for n in reach if D[n]['kind'] != 'theorem' and n not in _need}
# theorems carrying @[simp] travel with the definitions (their attribute must stay global)
# theorems that occur inside statements (as proof arguments) are needed by those statements too
embedded = {n for n in reach if D[n]['kind'] == 'theorem' and pname(n) not in PUB_NODES and (has_simp_attr(n) or n in _need or pname(n) in PUB_DECL_BUNDLE)}
grow = True
while grow:  # a def-embedded theorem's proof may use other theorems: embed those too
    grow = False
    for n in list(embedded | defmat):
        if pname(n) in PUB_DECL_BUNDLE: continue
        for d in D[n]['T'] | D[n]['V']:
            if D[d]['kind'] == 'theorem' and d not in embedded:
                embedded.add(d); grow = True
            elif D[d]['kind'] != 'theorem' and d not in defmat:
                defmat.add(d); proof_defs.discard(d); grow = True
defmat |= {n for n in reach if D[n]['kind'] != 'theorem' and pname(n) in PUB_DECL_BUNDLE}
proof_defs -= defmat
bundled = defmat | embedded
pub_bundled = {n for n in bundled if pname(n) in PUB_DECL_BUNDLE}
thms = {n for n in reach if n not in bundled and n not in proof_defs}
pub_nodes = {n for n in thms if pname(n) in PUB_NODES}

users = collections.defaultdict(set)
for n in reach:
    for d in D[n]['V'] | D[n]['T']:
        users[d].add(n)

nodes = set(ROOTS) | {n for n in thms if L(n) > 40} | (EXTRA_NODES & thms) | pub_nodes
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
inline = (thms - nodes) | proof_defs

def slug(n): return pname(n).replace('.', '_')

# ---------------------------------------------------------------- context scanning
OPEN_RE = re.compile(r'^(open\b.*|variable\b.*|include\b.*|omit\b.*|set_option\b.*|local notation\b.*|local infix.*|attribute \[local.*)$')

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

def prefixes(names):
    out = set()
    for n in names:
        parts = n.split('.')
        for k in range(1, len(parts)): out.add('.'.join(parts[:k]))
    return out
ALL_NS = prefixes(D)

def resolve_open(cmd, acc, avail):
    """Rewrite an `open` line written inside namespace `acc` so that it works at top level:
    project namespaces are spelled in full, and those not present in `avail` are dropped."""
    m = re.match(r'^open\s+(scoped\s+)?(.*)$', cmd)
    if not m: return cmd
    rest = m.group(2)
    mm = re.search(r'\s(hiding|renaming)\s|\(', rest)
    head, tail = (rest[:mm.start()], rest[mm.start():]) if mm else (rest, '')
    toks = []
    for t in head.split():
        full = None
        for k in range(len(acc), -1, -1):
            cand = '.'.join(acc[:k] + [t])
            if cand in ALL_NS: full = cand; break
        if full is None: toks.append(t)
        elif full in avail: toks.append(full)
    if not toks: return None
    if tail and len(toks) != len(head.split()): return None
    return 'open ' + (m.group(1) or '') + ' '.join(toks) + tail

def flat_context(n, avail):
    """Commands to recreate n's scope outside of any namespace (namespaces become `open`).
    `avail`: project namespaces that exist in the file being written."""
    nss, stack = context_at(D[n]['module'], D[n]['startLine'])
    out = []
    acc = []
    for k, nm, cs in stack:
        if k == 'ns':
            for part in nm.split('.'):
                acc.append(part)
                if '.'.join(acc) in avail: out.append('open ' + '.'.join(acc))
        for c in cs:
            if c.startswith('open'):
                r = resolve_open(c, acc, avail)
                if r: out.append(r)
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
            return (text[:kw_start], m.group(2), m.group(3), text[name_end:i].rstrip(), ':=', text[i + 2:])
        elif depth == 0 and re.match(r'(?<![\w.])where\b', masked[i:]) and (i == 0 or not re.match(r"[\w'.]", masked[i - 1])):
            return (text[:kw_start], m.group(2), m.group(3), text[name_end:i].rstrip(), '', ' ' + text[i:])
        elif depth == 0 and c == '\n' and re.match(r'\n\s*\|\s', masked[i:]):
            return (text[:kw_start], m.group(2), m.group(3), text[name_end:i].rstrip(), '', text[i:])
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
def_mods = sorted({D[n]['module'] for n in bundled - pub_bundled}, key=MODIDX.get)
def bundle_name(m):
    b = DEFPFX + '_' + '_'.join(m.split('.') if cfg.get('bundle_full_module') else m.split('.')[1:])
    # a module that already has a published bundle gets a fresh name for its new declarations
    return b + cfg.get('clash_suffix', 'More') if b in PUB_BUNDLE_MOD else b
BUNDLE_MOD = {bundle_name(m): m for m in ALLMODS}
BUNDLE_MOD.update(PUB_BUNDLE_MOD)
PUB_BY_MOD = collections.defaultdict(list)
for _b, _m in PUB_BUNDLE_MOD.items(): PUB_BY_MOD[_m].append(_b)
def bundle_of(n): return PUB_DECL_BUNDLE.get(pname(n)) or bundle_name(D[n]['module'])

def def_deps_of(names):
    s = set()
    for n in names:
        for d in D[n]['T'] | D[n]['V']:
            if d in bundled: s.add(bundle_of(d))
    return s

def ctx_bundles(mods, extra=()):
    """Definition bundles of every project module the given modules import (so that `variable`
    lines and other section context copied from those modules elaborate), plus `extra`,
    reduced to the ones not already imported by another."""
    ms = set()
    for m in mods: ms |= proj_closure(m)
    cand = {bundle_name(x) for x in ms if x in def_mods_set} | {b for x in ms for b in PUB_BY_MOD.get(x, [])} | set(extra)
    def cl(b): return proj_closure(BUNDLE_MOD[b]) - {BUNDLE_MOD[b]}
    covered = set()
    for b in cand:
        # a published bundle imports only published bundles, so it never covers a new one
        if b not in PUB_BUNDLE_MOD: covered |= {bundle_name(x) for x in cl(b) if x in def_mods_set}
        covered |= {pb for x in cl(b) for pb in PUB_BY_MOD.get(x, [])}
    return sorted(cand - covered, key=lambda b: MODIDX[BUNDLE_MOD[b]])
def_mods_set = set(def_mods)

files = {}
meta = {'definitions': [], 'theorems': [], 'solutions': []}
for m in def_mods:
    keep = {n for n in bundled - pub_bundled if D[n]['module'] == m}
    deps = [b for b in ctx_bundles([x for x in imports_of(m) if x in MODIDX], PUB_BY_MOD.get(m, [])) if b != bundle_name(m)]
    imps = mathlib_imports([m]) + ['Definitions.Def_' + b for b in deps]
    body = skeleton(m, keep)
    text = '\n'.join('import ' + i for i in imps) + '\n\n' + body
    files[f'Definitions/Def_{bundle_name(m)}.lean'] = apply_renames(text)
    meta['definitions'].append({'definition_name': bundle_name(m), 'module': m,
        'declarations': sorted(pname(n) for n in keep), 'imports_definitions': deps,
        'lines': [D[n]['startLine'] for n in sorted(keep)]})

BUNDLE_DEPS = dict(PUB_BUNDLE_DEPS)
BUNDLE_DEPS.update({d['definition_name']: d['imports_definitions'] for d in meta['definitions']})
def bundle_decls(bs):
    seen, st = set(), list(bs)
    while st:
        b = st.pop()
        if b in seen: continue
        seen.add(b); st += BUNDLE_DEPS.get(b, [])
    return {n for n in bundled if bundle_of(n) in seen}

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
    mods, kw, name, header, sep, body = split_decl(decl_text(n))
    return mods, header, sep, body

for n in sorted(nodes - pub_nodes, key=lambda n: (MODIDX[D[n]['module']], D[n]['startLine'])):
    m = D[n]['module']
    pre = prefix_lines(n)
    pre_set = [p for p in pre if p.startswith('set_option')]
    pre_vars = [p for p in pre if p.startswith(('omit', 'include', 'variable'))]
    mods, header, sep, body = statement_parts(n)
    tdefs = sorted({bundle_of(d) for d in D[n]['T'] if d in bundled})
    assert all(d in bundled for d in D[n]['T']), n
    nss = context_at(m, D[n]['startLine'])[0]
    def ctx_for(names):
        avail = prefixes(names)
        _, ctx = flat_context(n, avail)
        po = [resolve_open(re.sub(r'\s+in\s*$', '', p), nss, avail) for p in pre if p.startswith('open')]
        return ctx + [p for p in po if p]
    sb = ctx_bundles([m], tdefs) if not cfg.get('minimal_stub_imports') else tdefs
    stmt_imps = mathlib_imports([m]) + ['Definitions.Def_' + b for b in sb]
    preamble = '\n'.join('import ' + i for i in stmt_imps) + '\n\n' + \
        '\n'.join(ctx_for(bundle_decls(sb)) + pre_vars) + '\n'
    full = pname(n)
    formal = f'theorem {full}{header} := by sorry'
    preamble = apply_renames(preamble); formal = apply_renames(formal)
    files[f'Theorems/Thm_{slug(n)}.lean'] = preamble + '\n' + formal + '\n'

    H = inline_closure(n)
    nd, bd = node_and_def_deps(H | {n})
    nd.discard(n)
    allb = set(ctx_bundles([m] + [D[h]['module'] for h in H], bd | set(tdefs)))
    for d in nd: allb |= {bundle_of(x) for x in D[d]['T'] if x in bundled}
    sol_imps = mathlib_imports({m} | {D[h]['module'] for h in H}) + \
        ['Definitions.Def_' + b for b in ctx_bundles([m] + [D[h]['module'] for h in H], bd | set(tdefs))] + \
        ['Theorems.Thm_' + slug(d) for d in sorted(nd, key=lambda d: (MODIDX[D[d]['module']], D[d]['startLine']))]
    parts = ['\n'.join('import ' + i for i in sol_imps), '']
    for hm in sorted({D[h]['module'] for h in H}, key=MODIDX.get):
        keep = {h for h in H if D[h]['module'] == hm}
        parts.append('section\n' + skeleton(hm, keep) + 'end\n')
    parts.append('\n'.join(ctx_for(bundle_decls(allb) | set(nd) | H)))
    sol = '\n'.join(pre_set + pre_vars + [f'theorem solution{header} {sep}'.rstrip() + body])
    parts.append(sol)
    stext = apply_renames('\n'.join(parts).rstrip() + '\n')
    files[f'Solutions/Sol_{slug(n)}.lean'] = stext
    meta['theorems'].append({'theorem_name': full, 'slug': slug(n), 'module': m,
        'source_lines': [D[n]['startLine'], D[n]['endLine']], 'is_root': n in ROOTS,
        'has_doc': D[n]['hasDoc'], 'docstring': re.findall(r'/--(.*?)-/', mods, flags=re.S)[:1],
        'statement_definitions': tdefs, 'proof_imports_theorems': [pname(d) for d in nd],
        'inlined_helpers': sorted(pname(h) for h in H)})

# ---------------------------------------------------------------- write
# copies of the published files that the new ones import, so that the staged project compiles
import glob as _glob
for _out in PUB_DIRS:
    for _f in _glob.glob(os.path.join(_out, 'Definitions', '*.lean')) + _glob.glob(os.path.join(_out, 'Theorems', '*.lean')):
        _rel = os.path.relpath(_f, _out)
        if _rel not in files: files[_rel] = open(_f, encoding='utf-8').read()
meta['published_bundles_used'] = sorted({bundle_of(n) for n in pub_bundled})
meta['published_theorems_used'] = sorted(pname(n) for n in pub_nodes)
meta['published_decls_used'] = sorted(pname(n) for n in pub_bundled)
for p, t in files.items():
    fp = os.path.join(OUT, p); os.makedirs(os.path.dirname(fp), exist_ok=True)
    open(fp, 'w', encoding='utf-8').write(t)
json.dump(meta, open(os.path.join(OUT, 'plan.json'), 'w'), indent=1, ensure_ascii=False)
print(f'published items reused: {len(pub_bundled)} declarations from {len(meta["published_bundles_used"])} bundles, {len(pub_nodes)} theorems')
print(f'reachable {len(reach)}: {len(defmat)} defs, {len(embedded)} def-embedded theorems, '
      f'{len(nodes)} nodes, {len(inline)} inlined helpers ({len(proof_defs)} proof-only defs); {len(def_mods)} definition bundles')
