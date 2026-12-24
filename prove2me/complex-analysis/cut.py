#!/usr/bin/env python3
"""Cut ComplexAnalysis/ComplexAnalysis/*.lean into Prove2Me Theorems/ and Solutions/ files (staged/).
Every file is made from the source text by deleting and renaming, never by retyping."""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
SRCDIR = os.path.join(here, '../../ComplexAnalysis/ComplexAnalysis')
FILES = ['Holomorphic.lean', 'Classical.lean', 'Further.lean', 'Rouche.lean', 'Picard.lean', 'Reflection.lean']
# files whose Prove2Me header is just `import Mathlib` plus their own `open` lines, not the running header
STANDALONE = {'Rouche.lean', 'Picard.lean', 'Reflection.lean'}
S = os.path.join(here, 'staged')
NS = 'ComplexAnalysisExtra'
imports, opens, decls, origin, header = [], [], {}, {}, {}
for fn in FILES:
    src = open(os.path.join(SRCDIR, fn), encoding='utf-8').read()
    pre_lines = src.split(f'namespace {NS}\n', 1)[0].splitlines()
    if fn in STANDALONE:
        header[fn] = ('import Mathlib\n', ''.join(l + '\n' for l in pre_lines if l.startswith('open ')))
    else:
        for l in pre_lines:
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
    # third batch (Further.lean, Rouche.lean)
    'eq_of_tendsto_div': ([], []),
    'eq_of_forall_ne_add_mul': (['eq_of_re_mul_le'], []),
    'const_or_id_of_comp_self': ([], []),
    'entire_involutive': (['injective_entire_iff_affine'], []),
    'exists_norm_eq_one_leadingCoeff_le': ([], []),
    'norm_deriv_mul_le': ([], MOB + ['hasDerivAt_mob']),
    # fourth batch (Picard.lean, Reflection.lean)
    'little_picard': ([], []),
    'exp_add_exp_eq_one': (['little_picard'], []),
    'great_picard': ([], ['norm_le_on_sphere_of_omits', 'meromorphicAt_of_omits_zero_one']),
    'great_picard_frequently': (['great_picard'], []),
    'schwarz_reflection': ([], []),
}
# theorem -> Prove2Me theorems by other authors that its solution imports (module slug)
EXTERNAL = {
    'little_picard': ['MilnorDynamics_schottky_bound'],
    'great_picard': ['MilnorDynamics_schottky_bound'],
}
for d in ('Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
for name, (imps, helpers) in UPLOAD.items():
    imports, opens = header[origin[name]]  # files cut from Holomorphic.lean keep their first-batch header
    pre = imports + '\n' + opens + '\n'
    sig, sep, proof = sig_proof(name)
    full = f'{NS}.{name}'; slug = full.replace('.', '_')
    open(os.path.join(S, 'Theorems', f'Thm_{slug}.lean'), 'w').write(pre + f'theorem {full}{sig} := by sorry\n')
    sol = (imports + ''.join(f'import Theorems.Thm_{NS}_{i}\n' for i in imps)
           + ''.join(f'import Theorems.Thm_{e}\n' for e in EXTERNAL.get(name, [])) + '\n' + opens)
    if imps: sol += f'open {NS}\n'
    sol += '\n'
    if helpers:
        sol += f'namespace {NS}\n\n' + '\n\n'.join(decls[h] for h in helpers) + f'\n\nend {NS}\n\nopen {NS}\n\n'
    sol += f'theorem solution{sig}{sep}{proof.rstrip()}\n'
    open(os.path.join(S, 'Solutions', f'Sol_{slug}.lean'), 'w').write(sol)
# Solutions of open Prove2Me theorems by other authors: (module slug, theorem imports, helpers, proof term)
OPEN = {
    'QubitFreqSensing_theorem_5_4': (['Complex_circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt'], ['rouche'],
        'ComplexAnalysisExtra.rouche hr hf hg fun z hz => hlt z (mem_sphere_zero_iff_norm.1 hz)'),
}
for slug, (imps, helpers, term) in OPEN.items():
    stub = open(os.path.join(S, 'Theorems', f'Thm_{slug}.lean'), encoding='utf-8').read()
    stmt = stub[stub.index('theorem ', stub.index('-/')):].split(' := by sorry')[0]
    sig = stmt.split(None, 2)[2]
    imports, opens = header[origin[helpers[0]]]
    sol = imports + ''.join(f'import Theorems.Thm_{e}\n' for e in imps) + '\n' + opens + '\n'
    sol += f'namespace {NS}\n\n' + '\n\n'.join(decls[h] for h in helpers) + f'\n\nend {NS}\n\n'
    sol += f'theorem solution {sig} :=\n  {term}\n'
    open(os.path.join(S, 'Solutions', f'Sol_{slug}.lean'), 'w').write(sol)
print('cut', len(UPLOAD), 'theorems and', len(OPEN), 'open-problem solutions')
