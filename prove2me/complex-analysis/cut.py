#!/usr/bin/env python3
"""Cut ComplexAnalysis/ComplexAnalysis/Holomorphic.lean into Prove2Me Theorems/ and Solutions/ files (staged/).
Every file is made from the source text by deleting and renaming, never by retyping."""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(here, '../../ComplexAnalysis/ComplexAnalysis/Holomorphic.lean')
S = os.path.join(here, 'staged')
NS = 'ComplexAnalysisExtra'
src = open(SRC, encoding='utf-8').read()
imports = ''.join(l + '\n' for l in src.splitlines() if l.startswith('import '))
opens = next(l for l in src.splitlines() if l.startswith('open ')) + '\n'
body = src.split(f'namespace {NS}\n', 1)[1].rsplit(f'end {NS}', 1)[0]
decls = {}
for chunk in re.split(r'\n(?=/--)', body.strip('\n')):
    name = re.search(r'^theorem (\S+)', chunk, re.M).group(1)
    decls[name] = chunk.strip('\n')
def sig_proof(name):
    c = decls[name]; doc, rest = c.split('\ntheorem ', 1)
    sig, proof = rest.split(' := by\n', 1)
    return doc, sig[len(name):], proof
# theorem -> (other uploaded theorems its solution imports, helper declarations copied into the solution)
UPLOAD = {
    'casorati_weierstrass': ([], []),
    'dense_range_of_ne': ([], []),
    'polynomial_eval_injective': ([], []),
    'injective_entire_iff_affine': (['casorati_weierstrass', 'polynomial_eval_injective'], ['exists_polynomial_of_norm_le']),
    'holomorphic_implies_everything': ([], []),
}
for d in ('Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
pre = imports + '\n' + opens + '\n'
for name, (imps, helpers) in UPLOAD.items():
    doc, sig, proof = sig_proof(name)
    full = f'{NS}.{name}'; slug = full.replace('.', '_')
    open(os.path.join(S, 'Theorems', f'Thm_{slug}.lean'), 'w').write(
        pre + f'theorem {full}{sig} := by sorry\n')
    sol = imports + ''.join(f'import Theorems.Thm_{NS}_{i}\n' for i in imps) + '\n' + opens
    if imps: sol += f'open {NS}\n'
    sol += '\n'
    if helpers:
        sol += f'namespace {NS}\n\n' + '\n\n'.join(decls[h] for h in helpers) + f'\n\nend {NS}\n\nopen {NS}\n\n'
    sol += f'theorem solution{sig} := by\n{proof.rstrip()}\n'
    open(os.path.join(S, 'Solutions', f'Sol_{slug}.lean'), 'w').write(sol)
print('cut', len(UPLOAD), 'theorems')
