#!/usr/bin/env python3
"""Check a staged Prove2Me package against the original project.

1. Every Theorems stub states exactly the original theorem (pp.all text of the types agree).
2. Every Solutions file proves exactly its stub (`solution` and the stub have equal types),
   contains no `sorry`, and uses only standard axioms (sorryAx only via imported open stubs).
Usage: validate.py config.json
"""
import json, os, subprocess, sys, re, concurrent.futures as cf
cfg = json.load(open(sys.argv[1]))
_base = os.path.dirname(os.path.abspath(sys.argv[1]))
for _k in ('project_dir', 'graph', 'out_dir', 'overrides'):
    if cfg.get(_k) and not os.path.isabs(cfg[_k]): cfg[_k] = os.path.normpath(os.path.join(_base, cfg[_k]))
OUT = cfg['out_dir']; SRC = cfg['project_dir']; PFX = cfg['prefix']; ROOT = cfg.get('root_module', PFX)
plan = json.load(open(os.path.join(OUT, 'plan.json')))
TMP = '/tmp/p2m/validate'; os.makedirs(TMP, exist_ok=True)
lake = os.path.expanduser('~/.elan/bin/lake')
renames = dict(cfg.get('renames', {}))
_rf = os.path.join(OUT, 'renames.json')
if os.path.exists(_rf): renames.update(json.load(open(_rf)))
def apply_renames(text):
    for old in sorted(renames, key=len, reverse=True):
        text = re.sub(r"(?<![\w'₀-₉!?])" + re.escape(old) + r"(?![\w'₀-₉!?])", renames[old], text)
    return text
def orig_name(p):
    inv = {v: k for k, v in renames.items()}
    return '.'.join(inv.get(x, x) for x in p.split('.'))

DUMP = r'''
open Lean Meta
run_meta do
  let names : List (String × String) := NAMES
  let mut out : Array Json := #[]
  for (key, n) in names do
    let ci ← getConstInfo ((n.splitOn ".").foldl (fun acc s => Name.mkStr acc s) Name.anonymous)
    let s ← withOptions (fun o => o.setBool `pp.all true |>.setBool `pp.universes true |>.setBool `pp.deepTerms false |>.setBool `pp.proofs true) do
      let v := (ci.value? (allowOpaque := true)).getD (mkConst `none)
      let t ← ppExpr ci.type
      let b ← ppExpr v
      return toString t ++ (if key.startsWith "DEF:" then " := " ++ toString b else "")
    out := out.push (Json.mkObj [("key", toJson key), ("type", toJson s)])
  IO.FS.writeFile "OUTF" (Json.arr out).pretty
'''
def dump(cwd, imports, pairs, outf):
    lst = '[' + ', '.join(f'({json.dumps(a, ensure_ascii=False)}, {json.dumps(b, ensure_ascii=False)})' for a, b in pairs) + ']'
    src = '\n'.join('import ' + i for i in imports) + '\n' + DUMP.replace('NAMES', lst).replace('OUTF', outf)
    f = os.path.join(TMP, os.path.basename(outf) + '.lean'); open(f, 'w').write(src)
    r = subprocess.run([lake, 'env', 'lean', f], cwd=cwd, capture_output=True, text=True)
    if r.returncode: print(r.stdout[-3000:], r.stderr[-2000:]); sys.exit('dump failed')
    return {d['key']: d['type'] for d in json.load(open(outf))}

thms = plan['theorems']
defs = [d for b in plan['definitions'] for d in b['declarations']]
od = dump(SRC, [ROOT], [('DEF:' + d, orig_name(d)) for d in defs], TMP + '/odefs.json')
sd = dump(OUT, ['Definitions.Def_' + b['definition_name'] for b in plan['definitions']], [('DEF:' + d, d) for d in defs], TMP + '/sdefs.json')
od = {apply_renames(k): apply_renames(v) for k, v in od.items()}
dbad = [k for k in od if od[k] != sd.get(k)]
for k in dbad: print('DEFINITION MISMATCH', k)
print(f'definitions: {len(defs) - len(dbad)}/{len(defs)} identical (type and body)')
orig = dump(SRC, [ROOT], [(t['theorem_name'], orig_name(t['theorem_name'])) for t in thms], TMP + '/orig.json')
stub = dump(OUT, ['Theorems.Thm_' + t['slug'] for t in thms], [(t['theorem_name'], t['theorem_name']) for t in thms], TMP + '/stub.json')
bad = 0
for t in thms:
    k = t['theorem_name']
    if apply_renames(orig[k]) != stub[k]:
        bad += 1; print('STATEMENT MISMATCH', k); print('  orig:', orig[k][:400]); print('  stub:', stub[k][:400])
print(f'statements: {len(thms) - bad}/{len(thms)} identical')

# items reused from earlier packages: the published text must still match the current source
pbad = 0
pt, pdd = plan.get('published_theorems_used', []), plan.get('published_decls_used', [])
if pt or pdd:
    pimps = sorted({'Theorems.Thm_' + t.replace('.', '_') for t in pt} | {'Definitions.Def_' + b for b in plan.get('published_bundles_used', [])})
    po = dump(SRC, [ROOT], [('DEF:' + d, orig_name(d)) for d in pdd] + [(t, orig_name(t)) for t in pt], TMP + '/porig.json')
    ps = dump(OUT, pimps, [('DEF:' + d, d) for d in pdd] + [(t, t) for t in pt], TMP + '/pstaged.json')
    for k in po:
        if apply_renames(po[k]) != ps.get(k):
            pbad += 1; print('PUBLISHED ITEM CHANGED', k)
    print(f'published items reused: {len(po) - pbad}/{len(po)} still match the source')

CHECK = r'''
open Lean Meta
run_meta do
  let a := (← getConstInfo `solution).type
  let b := (← getConstInfo `TARGET).type
  unless a == b do throwError "type mismatch"
  let ax ← collectAxioms `solution
  let ok := #[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]
  for x in ax do
    unless ok.contains x do throwError m!"bad axiom {x}"
  logInfo m!"OK {ax}"
'''
def check(t):
    sol = open(os.path.join(OUT, 'Solutions', 'Sol_' + t['slug'] + '.lean')).read()
    if re.search(r'\bsorry\b', re.sub(r'--.*', '', sol)): return t['slug'], 'contains sorry'
    if f"import Theorems.Thm_{t['slug']}\n" in sol: return t['slug'], 'imports its own target'
    src = f"import Solutions.Sol_{t['slug']}\nimport Theorems.Thm_{t['slug']}\n" + CHECK.replace('TARGET', t['theorem_name'])
    f = os.path.join(TMP, 'chk_' + t['slug'] + '.lean'); open(f, 'w').write(src)
    r = subprocess.run([lake, 'env', 'lean', f], cwd=OUT, capture_output=True, text=True)
    if r.returncode or 'OK' not in r.stdout: return t['slug'], (r.stdout + r.stderr)[-600:]
    return t['slug'], None
fails = 0
with cf.ThreadPoolExecutor(4) as ex:
    for slug, err in ex.map(check, thms):
        if err: fails += 1; print('SOLUTION FAIL', slug, err)
print(f'solutions: {len(thms) - fails}/{len(thms)} prove their stub with standard axioms')
sys.exit(1 if bad or fails or dbad or pbad else 0)
