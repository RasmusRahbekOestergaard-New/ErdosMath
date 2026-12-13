#!/usr/bin/env python3
"""Build the upload manifest (every API payload, in upload order) for a staged package.

Hand-written titles and statements come from the config's `overrides` file; every other item gets
a draft statement converted from its Lean docstring (marked as such in the manifest).
Usage: metadata.py config.json
"""
import json, os, re, sys, collections
cfg = json.load(open(sys.argv[1]))
_base = os.path.dirname(os.path.abspath(sys.argv[1]))
for _k in ('project_dir', 'graph', 'out_dir', 'overrides'):
    if cfg.get(_k) and not os.path.isabs(cfg[_k]): cfg[_k] = os.path.normpath(os.path.join(_base, cfg[_k]))
OUT = cfg['out_dir']; REPO = cfg['repo_url']; SHA = cfg['source_sha']; REL = cfg['source_rel']
TAG = cfg['tag']
plan = json.load(open(os.path.join(OUT, 'plan.json')))
ov = json.load(open(cfg['overrides'])) if cfg.get('overrides') else {}
inv = {v: k for k, v in cfg.get('renames', {}).items()}

UNI = [('≤', r'\le '), ('≥', r'\ge '), ('≠', r'\ne '), ('≪', r'\ll '), ('∑*', r'\mathop{{\sum}^{*}}\limits '),
       ('∑', r'\sum '), ('∏', r'\prod '), ('∫', r'\int '), ('√', r'\sqrt '), ('‖', r'\|'), ('∣', r'\mid '),
       ('∈', r'\in '), ('→', r'\to '), ('↦', r'\mapsto '), ('⋆', r'\star '), ('·', r'\cdot '),
       ('×', r'\times '), ('…', r'\ldots '), ('−', '-'), ('⌊', r'\lfloor '), ('⌋', r'\rfloor '),
       ('χ̄', r'\bar\chi '), ('χ', r'\chi '), ('ψ', r'\psi '), ('φ', r'\varphi '), ('ϑ', r'\vartheta '),
       ('Λ', r'\Lambda '), ('μ', r'\mu '), ('ζ', r'\zeta '), ('π', r'\pi '), ('θ', r'\theta '),
       ('ε', r'\varepsilon '), ('τ', r'\tau '), ('β', r'\beta '), ('σ', r'\sigma '), ('δ', r'\delta '),
       ('α', r'\alpha '), ('κ', r'\kappa '), ('ξ', r'\xi '), ('ℓ', r'\ell '), ('γ', r'\gamma '),
       ('₀', '_0'), ('₁', '_1'), ('₂', '_2'), ('²', '^2'), ('ˣ', r'^\times'), ('∞', r'\infty '),
       ('ℤ', r'\mathbb{Z}'), ('ℝ', r'\mathbb{R}'), ('ℂ', r'\mathbb{C}'), ('ℕ', r'\mathbb{N}')]

def tex(s):
    for a, b in UNI: s = s.replace(a, b)
    s = re.sub(r'(?<![\\a-zA-Z])log', r'\\log ', s)
    s = re.sub(r'\s+', ' ', s).strip()
    return s

def md_from_doc(doc):
    """Docstring (Markdown with Lean-ish code spans) -> Markdown with KaTeX."""
    doc = re.sub(r'\s+', ' ', doc).strip()
    out = re.sub(r'`([^`]*)`', lambda m: '$' + tex(m.group(1)) + '$', doc)
    # unicode outside math
    for a, b in [('−', '-'), ('≤', '$\\le$'), ('≥', '$\\ge$')]: out = out.replace(a, b)
    return out

def src_link(module, a, b):
    path = cfg.get('source_rels', {}).get(module.split('.')[0], REL) + '/' + module.replace('.', '/') + '.lean'
    return f'{REPO}/blob/{SHA}/{path}#L{a}-L{b}'

def title_from(name, doc):
    if doc:
        m = re.search(r'\*\*(.+?)\*\*', doc)
        if m: return re.sub(r'`', '', m.group(1)).strip().rstrip('.')[:200]
    if doc:
        first = re.split(r'(?<=[.])\s', re.sub(r'\s+', ' ', doc).strip())[0]
        first = first.replace('`', '').strip().rstrip('.')
        if len(first) <= 200: return first
        return first[:197].rsplit(' ', 1)[0] + '...'
    short = name.split('.')[-1]
    return ('Lemma ' + short)[:200]

def read(p): return open(os.path.join(OUT, p), encoding='utf-8').read()

def split_stub(text):
    i = text.index('\ntheorem ')
    return text[:i].strip() + '\n', text[i + 1:].strip()

manifest = {'tag': TAG, 'environment': cfg['environment'], 'definitions': [], 'theorems': [], 'solutions': []}

for b in plan['definitions']:
    name = b['definition_name']
    o = ov.get('definitions', {}).get(name, {})
    decls = [d.split('.')[-1] for d in b['declarations']]
    lo = min(b['lines']);
    manifest['definitions'].append({
        'definition_name': name,
        'definition_title': o.get('title', f"Definitions from {b['module'].split('.')[-1]}: " + ', '.join(decls))[:200],
        'definition': read(f'Definitions/Def_{name}.lean'),
        'natural_language_statement': o.get('statement', 'Definitions used in the formal proof of ' + cfg['project_title'] + ': ' + ', '.join(f'`{d}`' for d in decls) + '. Each is stated in Lean exactly as in the source repository.'),
        'source': f"{REPO}/blob/{SHA}/{REL}/{b['module'].replace('.', '/')}.lean",
        'tags': [TAG], 'env': cfg['environment']['mathlib_rev'],
        'depends_on': b['imports_definitions']})

# theorems: leaves first (a theorem's proof imports only earlier ones)
th = {t['theorem_name']: t for t in plan['theorems']}
order, seen = [], set()
def visit(n):
    if n in seen: return
    seen.add(n)
    for d in th[n]['proof_imports_theorems']:
        if d in th: visit(d)  # others were published by an earlier package
    order.append(n)
for n in th: visit(n)

drafts = 0
for n in order:
    t = th[n]; o = ov.get('theorems', {}).get(n, {})
    doc = t['docstring'][0] if t['docstring'] else ''
    pre, formal = split_stub(read(f"Theorems/Thm_{t['slug']}.lean"))
    if 'statement' in o:
        nl = o['statement']
    else:
        drafts += 1
        nl = (md_from_doc(doc) if doc else f"Auxiliary lemma `{n.split('.')[-1]}`.") + \
             '\n\n_Role:_ a step in the formal proof of ' + cfg['project_title'] + '; the precise statement is the Lean statement above.'
    manifest['theorems'].append({
        'theorem_name': n, 'theorem_title': o.get('title', title_from(n, doc)),
        'preamble': pre, 'formal_statement': formal, 'natural_language_statement': nl,
        'source': src_link(t['module'], *t['source_lines']), 'tags': [TAG],
        'env': cfg['environment']['mathlib_rev'], 'private': False,
        'statement_draft': 'statement' not in o, 'is_target': t['is_root']})
    deps = t['proof_imports_theorems']
    expl = o.get('explanation') or (
        'Transplanted unchanged from the source repository (' + src_link(t['module'], *t['source_lines']) + ').' +
        (' The proof uses the platform theorems ' + ', '.join(f'`{d}`' for d in deps) + '.' if deps else '') +
        (' Helper lemmas inlined: ' + ', '.join(f'`{h.split(".")[-1]}`' for h in t['inlined_helpers']) + '.' if t['inlined_helpers'] else ''))
    manifest['solutions'].append({'theorem_name': n, 'file': f"Solutions/Sol_{t['slug']}.lean",
        'proof_type': 'prove', 'explanation': expl, 'imports_theorems': deps})

json.dump(manifest, open(os.path.join(OUT, '..', 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print(f"{len(manifest['definitions'])} definitions, {len(manifest['theorems'])} theorems "
      f"({len(manifest['theorems']) - drafts} hand-written statements, {drafts} drafted from docstrings)")
