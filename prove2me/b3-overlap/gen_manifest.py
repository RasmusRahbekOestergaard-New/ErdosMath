#!/usr/bin/env python3
"""Cut AdditiveCombinatorics/B3Overlap/B3Overlap.lean into Prove2Me items and write upload_manifest.json.

The B3 condition is reused from the b3-rigidity package (`B3Rigidity.IsB3`, identical body), so the
statements here sit on the same definition as the B3Rigidity theorems. The new definition bundle
Definitions/Def_B3Overlap.lean holds only `B3Overlap.MaxOverlap`. Each public theorem gets a statement
file and a self-contained solution: the source with both definitions removed (they come from the
imports; `open B3Rigidity` makes `IsB3` refer to the platform definition), every lemma and theorem
made private, and a final `theorem solution` with the exact statement type.
`B3Overlap.isB3_iff` is left out: it is the same as `B3Rigidity.isB3_iff`, already on Prove2Me."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
SRC_FILE = os.path.join(here, '..', '..', 'AdditiveCombinatorics', 'B3Overlap', 'B3Overlap.lean')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026"
TAGS = ['b3-overlap', 'b3-rigidity']
RIG = 'https://prove2.me/theorems/'
LINK = ('Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](' + RIG + '55d6c1aa-af87-569f-a342-521b2d9c1b97) '
        'and [`B3Rigidity.sharp`](' + RIG + '596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.')
CITE = ('Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). '
        'We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. ' + LINK)
IMPORT = 'import Mathlib.Combinatorics.Additive.CauchyDavenport\nimport Mathlib.Tactic.Ring\n'
src = open(SRC_FILE, encoding='utf-8').read()

isb3 = re.search(r'/-- In an equality of triple sums.*?x = u ∨ x = v ∨ x = w\n', src, re.S).group(0)
maxov = re.search(r'/-- The maximum is realized.*?≤ k\n', src, re.S).group(0)
DEF = IMPORT + '\nopen Finset Pointwise\n\nnamespace B3Overlap\n\n' + maxov + '\nend B3Overlap\n'

H = 'h : B3Rigidity.IsB3 A'
STMTS = {
 'B3Overlap.noCollision': ('No repeated sums when every translate meets B at most once',
   "{A B : Finset ℤ} (hm : ∀ t : ℤ, #(B ∩ (A + {t})) ≤ 1) :\n    #(A + B) = #A * #B",
   r"Let $A, B \subseteq \mathbb{Z}$ be finite. If every translate $A + t$ contains at most one point of $B$, then all sums $a + b$ are distinct: $|A + B| = |A|\,|B|$. (No B3 hypothesis.)",
   r"If $a + b = c + d$, then both $b$ and $d$ lie in $B \cap (A + (b - c))$, since $d = a + (b - c)$. That set has at most one point, so $b = d$ and then $a = c$. Hence $(a,b) \mapsto a+b$ is injective on $A \times B$."),
 'B3Overlap.overlap_bound': ('Overlap bound for sumsets with a B3 set',
   "{A B : Finset ℤ} {k : ℕ} (" + H + ") (hm : B3Overlap.MaxOverlap A B k) (hk : 1 ≤ k) :\n    #A * #B + (#B - k) * (k - 1) ≤ #(A + B) + B.card.choose 2",
   r"Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n$ and $B \subseteq \mathbb{Z}$ a finite set of size $m$, and let $k \ge 1$ be the largest number of points of $B$ in a translate of $A$. Then $|A + B| \ge nm - \binom{m}{2} + (m - k)(k - 1)$ (stated without subtraction of the binomial).",
   r"Translate $B$ so that $C = B \cap A$ has $k$ points, and let $D = B \setminus A$, of size $r = m - k$. Pair sums in $A$ are unique up to order, so $|A + C| = nk - \binom{k}{2}$, and two distinct translates of $A$ meet in at most one point, so $|A + D| \ge nr - \binom{r}{2}$. If $x \notin A$, then $A + x$ meets all of $A + A$ in at most one point: $a + x = b + c$ and $u + x = v + w$ give $a + v + w = u + b + c$, and the $B_3$ condition forces $a = u$. Hence $|(A + C) \cap (A + D)| \le r$, and $|A + B| \ge nk - \binom{k}{2} + nr - \binom{r}{2} - r = nm - \binom{m}{2} + r(k - 1)$."),
 'B3Overlap.below_half': ('Extra gap below half overlap',
   "{A B : Finset ℤ} {k : ℕ} (" + H + ") (hm : B3Overlap.MaxOverlap A B k) (hk : 2 ≤ k)\n    (hsmall : 2 * k < #B) :\n    #A * #B + (#B - k) * (k - 1) + (#B - k - 2) ≤ #(A + B) + B.card.choose 2",
   r"In the setting of `B3Overlap.overlap_bound`, if $2 \le k < m/2$, then $|A + B| \ge nm - \binom{m}{2} + (m - k)(k - 1) + (m - k - 2)$, strictly more than the overlap bound.",
   r"Apply the overlap argument again to the remainder $D = B \setminus A$ (after translating), which has size $r = m - k > k \ge 2$. Its own largest overlap $j$ satisfies $j \le k < r$. If $j = 1$, all $nr$ sums of $A + D$ are distinct, which is at least $nr - \binom{r}{2} + r - 2$ as $r \ge 3$. Otherwise the overlap bound for $D$ gives the same estimate, since $(r - j)(j - 1) - (r - 2) = (r - j - 1)(j - 2) \ge 0$. Using this improved estimate for $|A + D|$ in the count of `overlap_bound` gives the extra $r - 2$."),
 'B3Overlap.half_overlap': ('The overlap bound is attained exactly at half overlap',
   "{A : Finset ℤ} {k m : ℕ} (" + H + ") (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m ≤ #A) :\n    (∃ B : Finset ℤ, #B = m ∧ B3Overlap.MaxOverlap A B k ∧\n      #(A + B) + m.choose 2 = #A * m + (m - k) * (k - 1)) ↔ m ≤ 2 * k",
   r"Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n$ and $2 \le k \le m \le n$. Some $B$ of size $m$ with largest translate overlap $k$ has $|A + B| = nm - \binom{m}{2} + (m - k)(k - 1)$ if and only if $m \le 2k$. Together with `overlap_bound`, the minimum of $|A + B|$ over such $B$ equals the overlap bound exactly when at least half the points of $B$ can be aligned in one translate of $A$.",
   r"If $m > 2k$, `below_half` rules out equality. Conversely, if $m = k$ take $k$ points of $A$. Otherwise $r = m - k$ satisfies $1 \le r \le k$: choose $C \subseteq A$ of size $k$, $S \subseteq C$ of size $r$, $c \in A \setminus C$, and $a \in C$ if $r < k$, or $a \in A \setminus (C \cup \{c\})$ if $r = k$ (possible because $n \ge 2k \ge k + 2$). Put $t = a - c$ and $B = C \cup (S + t)$. Pair-sum uniqueness shows $S + t$ misses $A$; the translate $A$ holds $k$ points of $B$, $A + t$ holds the $r$ points of $S + t$ and at most one point of $C$ (none when $r = k$), and every other translate holds at most $2 \le k$. The $r$ sums $a + s = c + (s + t)$ lie in $(A + C) \cap (A + (S + t))$ and exhaust it by the key fact, so the count of `overlap_bound` is exact."),
 'B3Overlap.second_size_iff': ('Classification of the second smallest sumset with a B3 set',
   "{A B : Finset ℤ} (" + H + ") (hn : 5 ≤ #A) (hb : #B = #A) :\n    #(A + B) = #A * (#A + 1) / 2 + #A - 2 ↔\n      ∃ t : ℤ, ∃ b ∈ A, ∃ x ∉ A, B + {t} = insert x (A.erase b) ∧\n        ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w",
   r"Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 5$ and $B \subseteq \mathbb{Z}$ of size $n$. Then $|A + B| = n(n+1)/2 + n - 2$ (the second smallest value, see `B3Rigidity.rigidity`) if and only if some translate of $B$ is $(A \setminus \{b\}) \cup \{x\}$ with $b \in A$, $x \notin A$ and $x = u + v - w$ for some $u, v, w \in A$ with $v \ne b$.",
   r"Let $k$ be the largest translate overlap. $k = 1$ gives $n^2$ sums and $k = n$ makes $B$ a translate of $A$ with $n(n+1)/2$ sums, both too many or too few. The overlap bound gives $n(n+1)/2 + n - 2 + (n - k - 1)(k - 2)$, so $k = 2$ or $k = n - 1$, and `below_half` excludes $k = 2$ (as $n \ge 5$). So a translate of $B$ is $(A \setminus \{b\}) \cup \{x\}$ with $x \notin A$. Then $|A + B| = n(n+1)/2 - 1 + n - |(A + x) \cap (A + (A \setminus \{b\}))|$, and that intersection has at most one point by the key fact, so the size is right exactly when it is nonempty, i.e. when $x + w = u + v$ with $v \ne b$."),
}
ARGS = {'noCollision': ' hm', 'overlap_bound': ' h hm hk', 'below_half': ' h hm hk hsmall',
        'half_overlap': ' h hk hkm hm', 'second_size_iff': ' h hn hb'}
TARGETS = ('overlap_bound', 'half_overlap', 'second_size_iff')
DEFIMP = 'import Definitions.Def_B3Rigidity\nimport Definitions.Def_B3Overlap\n'
PRE = IMPORT + DEFIMP + '\nopen Finset Pointwise\n\n'

body = src.replace(isb3, '').replace(maxov, '')
body = body.replace('namespace B3Overlap\nopen Finset Pointwise\n', 'namespace B3Overlap\nopen Finset Pointwise B3Rigidity\n', 1)
body = re.sub(r'\n#print axioms .*', '', body).rstrip() + '\n'
body = re.sub(r'^-- Equivalence with the usual definition.*?\n(?=\n-- An outside)', '', body, flags=re.S | re.M)
body = re.sub(r'^theorem ', 'private theorem ', body, flags=re.M)
body = body.replace('import Mathlib.Tactic.Ring\n', 'import Mathlib.Tactic.Ring\n' + DEFIMP, 1)
assert 'sorry' not in body and 'isB3_iff' not in body and 'def IsB3' not in body and 'def MaxOverlap' not in body

for d in ('Definitions', 'Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
open(os.path.join(S, 'Definitions', 'Def_B3Overlap.lean'), 'w').write(DEF)
man = {'tag': 'b3-overlap', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
  'published': ['b3-rigidity (Definitions.Def_B3Rigidity)'],
  'definitions': [{'definition_name': 'B3Overlap', 'definition_title': 'Largest overlap of a set with the translates of another',
    'definition': DEF,
    'natural_language_statement': r'`B3Overlap.MaxOverlap A B k` says that $k = \max_{t \in \mathbb{Z}} |B \cap (A + t)|$: some translate of $A$ contains exactly $k$ points of $B$, and none contains more.' + '\n\n' + CITE,
    'source': SRC, 'tags': TAGS, 'env': ENV, 'depends_on': []}],
  'theorems': [], 'solutions': []}
for name, (title, sig, nl, expl) in STMTS.items():
    short = name.split('.')[-1]
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_B3Overlap_{short}.lean'), 'w').write(PRE + stmt + '\n')
    sol = body + f'\nopen Finset Pointwise in\ntheorem solution {sig} :=\n  B3Overlap.{short}{ARGS[short]}\n'
    open(os.path.join(S, 'Solutions', f'Sol_B3Overlap_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': PRE,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': short in TARGETS})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_B3Overlap_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' The solution uses only propext, Classical.choice and Quot.sound.',
      'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
