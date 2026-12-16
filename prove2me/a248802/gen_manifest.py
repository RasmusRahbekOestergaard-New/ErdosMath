#!/usr/bin/env python3
"""Write upload_manifest.json for the a248802 package (files in staged/ are cut from A248802.lean by hand)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Chai Wah Wu, Conjecture 7 in OEIS A248802 (Jul 13 2026), https://oeis.org/A248802"
TAGS = ['oeis-a248802']
CITE = ("Source: OEIS [A248802](https://oeis.org/A248802), $a(k)$ = least prime factor of $2^{2^k+2}+3$; Conjecture 7 there "
        "(Chai Wah Wu, 13 July 2026) reads: if $n \\not\\equiv 19 \\pmod{29}$, then $a(300n+68) = 2251$. "
        "Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every divisor $2 \\le d \\le 2251$, "
        "evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). "
        "This is not the first proof of Conjecture 7: D. Bhattacharjee's preprint (preprints.org 202612.0981, December 2026) proves it on paper, "
        "and the GitHub repository anaxia-research/a248802-least-prime-factors gives a Lean proof.")
def read(p): return open(os.path.join(S, p), encoding='utf-8').read()
def stmt(p, name):
    txt = read(p); pre = txt.split('theorem ' + name)[0]; st = txt[len(pre):].rstrip('\n')
    assert st.endswith(':= by sorry'); return pre, st
NL_EXACT = ("For $k \\ge 0$ let $a(k)$ be the least prime factor of $2^{2^k+2}+3$ (OEIS A248802). For every integer $n \\ge 0$,\n\n"
            "$$a(300n+68) = \\begin{cases} 1399 & \\text{if } n \\equiv 19 \\pmod{29},\\\\ 2251 & \\text{otherwise.} \\end{cases}$$\n\n"
            "This settles Wu's Conjecture 7 and also gives the value on the residue class the conjecture excludes. "
            "The value $1399$ there is consistent with Wu's Conjecture 4 ($a(58m+26) = 1399$ outside the classes of Conjectures 1 to 3), "
            "since $300n+68 \\equiv 26 \\pmod{58}$ when $n \\equiv 19 \\pmod{29}$.\n\n"
            "**Formalization Note** The least prime factor is `Nat.minFac`, which for a number at least 2 is its smallest prime divisor.")
NL_C7 = ("Wu's Conjecture 7 for OEIS A248802. For $k \\ge 0$ let $a(k)$ be the least prime factor of $2^{2^k+2}+3$. "
         "If $n \\ge 0$ and $n \\not\\equiv 19 \\pmod{29}$, then\n\n$$a(300n+68) = 2251.$$\n\n"
         "The excluded class is exactly where $1399$ divides $2^{2^{300n+68}+2}+3$; see `WuSeven.exact_minFac`.\n\n"
         "**Formalization Note** The least prime factor is `Nat.minFac`.")
EXPL_EXACT = ("For each $d$ from 2 to 2251, the residues $x_k = 2^{2^k} \\bmod d$ satisfy $x_{k+1} = x_k^2 \\bmod d$, and $d$ divides "
              "$2^{2^k+2}+3$ exactly when $4x_k + 3 \\equiv 0 \\pmod d$. Starting from $k = 68$, a proposed return time $L$ is found and the "
              "scan checks that the orbit really returns after $L$ squarings, so $x_{68+i}$ depends only on $i \\bmod L$. Along one period the "
              "scan checks, at every step $i$ divisible by $\\gcd(300, L)$, that $d$ divides the term iff $d = 2251$; for $d = 1399$ "
              "it checks $L = 29$ and that 1399 divides exactly when $i \\equiv 16 \\pmod{29}$, which for $i = 300n$ means $n \\equiv 19 \\pmod{29}$. "
              "The whole table (2250 moduli) is evaluated by the Lean kernel with `decide +kernel` (about 40 s locally). "
              "Since 2251 always divides the term, the least prime factor is 2251, or 1399 on the exceptional class. "
              "Proof by Rasmus Østergaard, with assistance from ChatGPT. Uses only propext, Classical.choice and Quot.sound.")
EXPL_C7 = "Immediate from `WuSeven.exact_minFac`: when $n \\not\\equiv 19 \\pmod{29}$ the case split gives 2251. Proof by Rasmus Østergaard, with assistance from ChatGPT."
man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV}, 'definitions': [], 'theorems': [], 'solutions': []}
for name, title, nl, f in [
    ('WuSeven.exact_minFac', 'Least prime factor of $2^{2^{300n+68}+2}+3$: 1399 if $n \\equiv 19 \\pmod{29}$, else 2251', NL_EXACT, 'Thm_WuSeven_exact_minFac.lean'),
    ('WuSeven.conjecture_seven', "Wu's Conjecture 7 for OEIS A248802", NL_C7, 'Thm_WuSeven_conjecture_seven.lean')]:
    pre, st = stmt('Theorems/' + f, name)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': pre, 'formal_statement': st,
        'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS, 'env': ENV,
        'private': False, 'statement_draft': False, 'is_target': True})
man['solutions'] = [
    {'theorem_name': 'WuSeven.exact_minFac', 'file': 'Solutions/Sol_WuSeven_exact_minFac.lean', 'proof_type': 'prove', 'explanation': EXPL_EXACT, 'imports_theorems': []},
    {'theorem_name': 'WuSeven.conjecture_seven', 'file': 'Solutions/Sol_WuSeven_conjecture_seven.lean', 'proof_type': 'prove', 'explanation': EXPL_C7, 'imports_theorems': ['WuSeven.exact_minFac']}]
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
