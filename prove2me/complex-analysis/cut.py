#!/usr/bin/env python3
"""Cut ComplexAnalysis/ComplexAnalysis/*.lean into Prove2Me Theorems/ and Solutions/ files (staged/).
Every file is made from the source text by deleting and renaming, never by retyping."""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
SRCDIR = os.path.join(here, '../../ComplexAnalysis/ComplexAnalysis')
FILES = ['Holomorphic.lean', 'Classical.lean']
S = os.path.join(here, 'staged')
NS = 'ComplexAnalysisExtra'
imports, opens, decls, origin, header = [], [], {}, {}, {}
for fn in FILES:
    src = open(os.path.join(SRCDIR, fn), encoding='utf-8').read()
    for l in src.split(f'namespace {NS}\n', 1)[0].splitlines():
        if l.startswith('import Mathlib') and l not in imports: imports.append(l)
        if l.startswith('open ') and l not in opens: opens.append(l)
    header[fn] = (''.join(l + '\n' for l in imports), ''.join(l + '\n' for l in opens))
    body = src.split(f'namespace {NS}\n', 1)[1].rsplit(f'end {NS}', 1)[0]
    for chunk in re.split(r'\n\n(?=/--|theorem |lemma |noncomputable def |def )', body.strip('\n')):
        name = re.search(r'^(?:theorem|lemma|noncomputable def|def) (\S+)', chunk, re.M).group(1)
        decls[name] = chunk.strip('\n'); origin[name] = fn
def sig_proof(name):
    doc, rest = decls[name].split('\ntheorem ', 1)
    sep = ' := by\n' if ' := by\n' in rest else ' :=\n'
    sig, proof = rest.split(sep, 1)
    return sig[len(name):], sep, proof
MOB = ['mob', 'one_sub_conj_mul_ne_zero', 'normSq_one_sub_sub', 'norm_mob_lt', 'mob_mapsTo', 'mob_self',
       'mob_zero', 'mob_neg_mob', 'differentiableOn_mob']
# theorem -> (other uploaded theorems its solution imports, helper declarations copied into the solution)
UPLOAD = {
    'casorati_weierstrass': ([], []),
    'dense_range_of_ne': ([], []),
    'polynomial_eval_injective': ([], []),
    'injective_entire_iff_affine': (['casorati_weierstrass', 'polynomial_eval_injective'], ['exists_polynomial_of_norm_le']),
    'holomorphic_implies_everything': ([], []),
    # second batch (Classical.lean)
    'schwarz_pick': ([], MOB),
    'eqOn_id_of_two_fixed_points': ([], MOB),
    'norm_deriv_le_two_mul_re': ([], []),
    'eqOn_of_isMinOn_norm': ([], []),
    'exists_mem_frontier_isMinOn_norm': ([], []),
    'eq_of_re_mul_le': ([], []),
    'eq_of_re_le': (['eq_of_re_mul_le'], []),
    'exists_polynomial_of_meromorphicAt_inv': ([], ['exists_polynomial_of_norm_le']),
    'meromorphicAt_of_tendsto_cobounded': (['casorati_weierstrass'], []),
    'exists_polynomial_of_tendsto_cobounded': (['meromorphicAt_of_tendsto_cobounded', 'exists_polynomial_of_meromorphicAt_inv'], []),
    'exists_cos_sin_of_sq_add_sq': ([], ['exists_hasDerivAt_of_differentiable', 'exists_eq_exp_of_ne_zero']),
    'exists_eq_const_mul_of_norm_le': ([], []),
}
for d in ('Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
for name, (imps, helpers) in UPLOAD.items():
    imports, opens = header[origin[name]]  # files cut from Holomorphic.lean keep their first-batch header
    pre = imports + '\n' + opens + '\n'
    sig, sep, proof = sig_proof(name)
    full = f'{NS}.{name}'; slug = full.replace('.', '_')
    open(os.path.join(S, 'Theorems', f'Thm_{slug}.lean'), 'w').write(pre + f'theorem {full}{sig} := by sorry\n')
    sol = imports + ''.join(f'import Theorems.Thm_{NS}_{i}\n' for i in imps) + '\n' + opens
    if imps: sol += f'open {NS}\n'
    sol += '\n'
    if helpers:
        sol += f'namespace {NS}\n\n' + '\n\n'.join(decls[h] for h in helpers) + f'\n\nend {NS}\n\nopen {NS}\n\n'
    sol += f'theorem solution{sig}{sep}{proof.rstrip()}\n'
    open(os.path.join(S, 'Solutions', f'Sol_{slug}.lean'), 'w').write(sol)
print('cut', len(UPLOAD), 'theorems')
