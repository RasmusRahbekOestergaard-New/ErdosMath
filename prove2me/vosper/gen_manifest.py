#!/usr/bin/env python3
"""Write upload_manifest.json for the vosper package (files in staged/ are cut from Vosper.lean by hand)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "A. G. Vosper, The critical pairs of subsets of a group of prime order, J. London Math. Soc. 31 (1956), 200-205"
TAGS = ['vosper']
CITE = ('Source: A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc. 31 (1956). '
        'An independent, machine-verified proof by Rasmus Østergaard, with assistance from ChatGPT, written by minimal fragments '
        '(Hamidoune\'s method) directly on Mathlib\'s Cauchy–Davenport. Another proof of the same theorem is on Prove2Me as '
        '`AbelianPromises.Dichotomy.vosper`.')
def read(p): return open(os.path.join(S, p), encoding='utf-8').read()
NL = (r"Let $p$ be prime and $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|A|, |B| \ge 2$ and "
      r"$|A + B| = |A| + |B| - 1 \le p - 2$. Then there are $d \ne 0$ and $a, b$ such that "
      r"$A = \{a + id : 0 \le i < |A|\}$ and $B = \{b + jd : 0 \le j < |B|\}$: both sets are arithmetic progressions with the same common difference."
      "\n\n_Role:_ Vosper's inverse theorem for the equality case of the Cauchy–Davenport inequality.")
EXPL = (r"Hamidoune's isoperimetric method, on top of Mathlib's Cauchy–Davenport theorem. Call $(A, H)$ critical if $|H| \ge 2$ and "
        r"$|A + H| = |A| + |H| - 1 \le p - 2$, and fix a critical partner $H$ of $A$ of least size $h$ (a 2-atom). "
        r"(1) The set $D = -(G \setminus (A + H))$ is another critical partner, so $h \le |D|$, i.e. $|A| + 2h - 1 \le p$. "
        r"(2) If two translates $X, Y$ of $H$ share $i \ge 2$ elements, inclusion–exclusion and Cauchy–Davenport make $(A, X \cap Y)$ critical, so $i \ge h$ and $X = Y$; "
        r"hence distinct translates of $H$ meet in at most one element. "
        r"(3) Taking a 2-atom $K$ for $H$ and comparing two shifts in each direction gives $|K| = h$, and a third shift would force $h \le 2$; so $h = 2$. "
        r"(4) With $H = \{x, y\}$ and $d = y - x$, $|A \cup (A + d)| = |A| + 1$, which forces $A$ to be one progression of step $d$ (counting uncovered terms by induction). "
        r"(5) The sets $S_j = \bigcup_{i<j} (B + id)$ grow by at least one element per step but by $|A| - 1$ in total, so the first step adds exactly one element and $B$ is a progression of step $d$ too. "
        r"The solution uses only propext, Classical.choice and Quot.sound.")
man = {'tag': 'vosper', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
  'definitions': [{'definition_name': 'Vosper', 'definition_title': 'Arithmetic progressions in ZMod p',
    'definition': read('Definitions/Def_Vosper.lean'),
    'natural_language_statement': r'`Vosper.progression a d n` is the set $\{a + i d : 0 \le i < n\}$ of the first $n$ terms of the arithmetic progression in $\mathbb{Z}/p\mathbb{Z}$ with start $a$ and common difference $d$.' + '\n\n' + CITE,
    'source': SRC, 'tags': TAGS, 'env': ENV, 'depends_on': []}],
  'theorems': [], 'solutions': []}
txt = read('Theorems/Thm_Vosper_vosper.lean')
pre = txt.split('theorem Vosper.vosper')[0]; stmt = txt[len(pre):].rstrip('\n')
assert stmt.endswith(':= by sorry')
man['theorems'].append({'theorem_name': 'Vosper.vosper', 'theorem_title': "Vosper's theorem", 'preamble': pre,
  'formal_statement': stmt, 'natural_language_statement': NL + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
  'env': ENV, 'private': False, 'statement_draft': False, 'is_target': True})
man['solutions'].append({'theorem_name': 'Vosper.vosper', 'file': 'Solutions/Sol_Vosper_vosper.lean',
  'proof_type': 'prove', 'explanation': EXPL, 'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
