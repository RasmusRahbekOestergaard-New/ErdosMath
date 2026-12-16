#!/usr/bin/env python3
"""Write upload_manifest.json for the wilson-factorials package (files in staged/ are hand-written)."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676"
LOC = {'composite_double': 'Theorem 6', 'exception_nine': 'Theorem 6 (the exception n = 9)', 'reflection': 'auxiliary lemma for Theorems 2 and 5', 'super_wilson': 'Theorem 2', 'hyper_mul_super': 'auxiliary identity for Theorem 5', 'hyper_wilson': 'Theorem 5'}
TAGS = ['wilson-factorials']
CITE = ('Source: C. Aebi and G. Cairns, *Generalizations of Wilson\'s theorem for double-, hyper-, sub- and '
        'superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.')
def read(p): return open(os.path.join(S, p), encoding='utf-8').read()
thms = [
 ('composite_double', 'Odd composites n > 9 divide (n-1)!!', True,
  r'Let $n > 9$ be an odd composite number. Then $n \mid (n-1)!!$, where $(n-1)!! = (n-1)(n-3)\cdots 2$.'
  '\n\n_Role:_ Theorem 6 of Aebi–Cairns, the double-factorial analogue of the fact that a composite $n > 4$ divides $(n-1)!$. The bound is sharp: see `exception_nine`.',
  r'Write $n - 1 = 2m$, so $(n-1)!! = 2^m m!$, and it suffices that $n \mid m!$. Write $n = ab$ with $2 \le a, b$; both are at most $m$. If $a \ne b$, the two distinct factors $a, b \le m$ give $ab \mid m!$. If $n = a^2$, then $a \ge 5$ (as $n > 9$ is odd), so $a < 2a \le m$ and $a \cdot 2a \mid m!$, hence $a^2 \mid m!$.', []),
 ('exception_nine', 'The exception n = 9: 8!! is 6 mod 9', False,
  r'$8!! = 8 \cdot 6 \cdot 4 \cdot 2 = 384 \equiv 6 \pmod 9$; in particular $9 \nmid 8!!$.'
  '\n\n_Role:_ shows that the bound $n > 9$ in `composite_double` (Aebi–Cairns, Theorem 6) cannot be lowered.',
  'Direct computation by `decide`.', []),
 ('reflection', 'Complementary factorials mod p', False,
  r'Let $p$ be prime and $a + b + 1 = p$. Then $a!\, b! \equiv (-1)^{a+1} \pmod p$ (in $\mathbb{Z}/p$).'
  '\n\n_Role:_ the key lemma behind `super_wilson` and `hyper_wilson`; for $a = 0$ it is Wilson\'s theorem.',
  r'Induction on $a$. For $a = 0$ this is Wilson\'s theorem $(p-1)! \equiv -1$. For the step, $b + 1 \equiv -(a+1) \pmod p$, so $a!\,(b+1)! \equiv -(a+1)\,a!\,b! = -(a+1)!\,b!$. The inductive hypothesis for $(a, b+1)$ gives $a!\,(b+1)! \equiv (-1)^{a+1}$, hence $(a+1)!\,b! \equiv (-1)^{a+2}$.', []),
 ('super_wilson', "Wilson's theorem for superfactorials", True,
  r'For every prime $p$, $\mathrm{sf}(p-1) \equiv (p-1)!! \pmod p$, where $\mathrm{sf}(n) = \prod_{k=1}^{n} k!$ is the superfactorial.'
  '\n\n_Role:_ Theorem 2 of Aebi–Cairns.',
  r'For $p = 2$ check directly. Otherwise $p - 1 = 2m$ and $\mathrm{sf}(2m) = 2^m m! \cdot \bigl(\prod_{i<m} (2i+1)!\bigr)^2 = (2m)!! \cdot P^2$. Pairing $(2i+1)!$ with $(2(m-1-i)+1)!$, whose indices add to $p-1$, the reflection lemma gives each pair $\equiv (-1)^{2(i+1)} = 1$, so $P^2 \equiv 1$.', ['reflection']),
 ('hyper_mul_super', 'Hyperfactorial times superfactorial', False,
  r'For all $n$, $H(n)\, \mathrm{sf}(n) = (n!)^{n+1}$, where $H(n) = \prod_{k=1}^{n} k^k$ is the hyperfactorial and $\mathrm{sf}(n) = \prod_{k=1}^{n} k!$.'
  '\n\n_Role:_ identity used to deduce `hyper_wilson` from `super_wilson`.',
  r'Each $k \le n$ occurs $k$ times in $H(n)$ and $n + 1 - k$ times in $\mathrm{sf}(n)$, so $n+1$ times in the product. Formally, induction on $n$.', []),
 ('hyper_wilson', "Wilson's theorem for hyperfactorials", True,
  r'For every odd prime $p$, $H(p-1) \equiv (-1)^{(p-1)/2}\, (p-1)!! \pmod p$, where $H(n) = \prod_{k=1}^{n} k^k$. So the sign is $+$ for $p \equiv 1 \pmod 4$ and $-$ for $p \equiv 3 \pmod 4$.'
  '\n\n_Role:_ Theorem 5 of Aebi–Cairns.',
  r'Reduce $H(p-1)\,\mathrm{sf}(p-1) = ((p-1)!)^p$ mod $p$: by Wilson and Fermat the right side is $-1$, and by `super_wilson` $\mathrm{sf}(p-1) \equiv (p-1)!!$, so $H(p-1)\,(p-1)!! \equiv -1$. With $p - 1 = 2m$, $((2m)!!)^2 = 4^m (m!)^2 \equiv (-1)^{m+1}$ by Fermat and the reflection lemma with $a = b = m$. Multiplying the claim by $(2m)!! \ne 0$ gives $-1 = (-1)^m (-1)^{m+1}$.', ['reflection', 'super_wilson', 'hyper_mul_super']),
]
pre_of = lambda txt: txt.split('theorem WilsonFactorials.')[0]
man = {'tag': 'wilson-factorials', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
  'definitions': [{'definition_name': 'WilsonFactorials', 'definition_title': 'Hyperfactorial',
    'definition': read('Definitions/Def_WilsonFactorials.lean'),
    'natural_language_statement': r'`hyperFactorial n` is the hyperfactorial $H(n) = \prod_{k=1}^{n} k^k$ (OEIS A002109), with $H(0) = 1$.' + '\n\n' + CITE,
    'source': SRC + ', hyperfactorial H(n) (Theorem 5)', 'tags': TAGS, 'env': ENV, 'depends_on': []}],
  'theorems': [], 'solutions': []}
for k, title, tgt, nl, expl, deps in thms:
    txt = read(f'Theorems/Thm_WilsonFactorials_{k}.lean')
    pre = pre_of(txt); stmt = txt[len(pre):].rstrip('\n')
    assert stmt.endswith(':= by sorry')
    man['theorems'].append({'theorem_name': f'WilsonFactorials.{k}', 'theorem_title': title, 'preamble': pre,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC + ', ' + LOC[k], 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': tgt})
    man['solutions'].append({'theorem_name': f'WilsonFactorials.{k}', 'file': f'Solutions/Sol_WilsonFactorials_{k}.lean',
      'proof_type': 'prove', 'explanation': expl, 'imports_theorems': [f'WilsonFactorials.{d}' for d in deps]})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
