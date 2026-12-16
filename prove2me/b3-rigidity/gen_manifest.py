#!/usr/bin/env python3
"""Cut AdditiveCombinatorics/B3Rigidity/B3Rigidity.lean into Prove2Me items and write upload_manifest.json.

Definitions/Def_B3Rigidity.lean holds `B3Rigidity.IsB3`. Each of the four public theorems gets a
statement file and a self-contained solution: the whole source with the definition removed, every
lemma and theorem made private, and a final `theorem solution` with the exact statement type."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
SRC_FILE = os.path.join(here, '..', '..', 'AdditiveCombinatorics', 'B3Rigidity', 'B3Rigidity.lean')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026"
TAGS = ['b3-rigidity']
CITE = ('Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). '
        'We found no earlier statement of the gap theorem in the literature; priority has not been established.')
IMPORT = 'import Mathlib.Combinatorics.Additive.CauchyDavenport\nimport Mathlib.Tactic.Ring\n'
src = open(SRC_FILE, encoding='utf-8').read()

# --- definition
m = re.search(r'/-- In an equality of triple sums.*?x = u ∨ x = v ∨ x = w\n', src, re.S)
defn = m.group(0)
DEF = IMPORT + '\nnamespace B3Rigidity\n\n' + defn + '\nend B3Rigidity\n'

# --- statements (binders made explicit; the source uses section variables)
STMTS = {
 'B3Rigidity.isB3_iff': ('Equivalent form of the B3 condition',
   "{A : Finset ℤ} : B3Rigidity.IsB3 A ↔\n    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,\n      x + y + z = u + v + w → List.Perm [x,y,z] [u,v,w]",
   r"For a finite set $A \subseteq \mathbb{Z}$, `B3Rigidity.IsB3 A` holds if and only if any two triples $(x,y,z), (u,v,w) \in A^3$ with $x+y+z = u+v+w$ are permutations of each other, i.e. $A$ is a $B_3$ set in the usual sense (repetitions allowed).",
   r"($\Rightarrow$) Adding the same element to both sides of a pair-sum equality shows that pair sums are unique up to order. The B3 condition puts $x$ among $u, v, w$; cancelling it leaves a pair-sum equality, so the remaining two elements also agree up to order. ($\Leftarrow$) If the triples are permutations of each other, $x$ occurs among $u, v, w$."),
 'B3Rigidity.translate_size': ('Translates realize the triangular minimum',
   "{A : Finset ℤ} (h : B3Rigidity.IsB3 A) (t : ℤ) :\n    #(A + (A + {t})) = #A * (#A + 1) / 2",
   r"If $A \subseteq \mathbb{Z}$ is a finite $B_3$ set of size $n$ and $t \in \mathbb{Z}$, then $|A + (A + t)| = n(n+1)/2$.",
   r"Translation does not change the size, so this is $|A + A|$. For $C \subseteq A$ of size $k$ one has $|A + C| = nk - \binom{k}{2}$, by adding the translates $A + c$ one at a time: the new translate $A + x$ meets the earlier ones exactly in $C + x$, by uniqueness of pair sums. With $C = A$ this gives $n^2 - \binom{n}{2} = n(n+1)/2$."),
 'B3Rigidity.rigidity': ('Sumset gap for B3 sets',
   "{A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : #B = #A) (ha : 3 ≤ #A)\n    (hnt : ∀ t : ℤ, B ≠ A + {t}) :\n    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B)",
   r"Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 3$ and let $B \subseteq \mathbb{Z}$ have size $n$ and not be a translate of $A$. Then $|A + B| \ge n(n+1)/2 + n - 2$." + "\n\n" + r"_Role:_ together with `translate_size` and `sharp`, the two smallest values of $|A + B|$ over $n$-element sets $B$ are $n(n+1)/2$ (exactly the translates of $A$) and $n(n+1)/2 + n - 2$.",
   r"Two translates $A + x$, $A + y$ ($x \ne y$) meet in at most one point, by uniqueness of pair sums. Key fact: if $x \notin A$ then $A + x$ meets the whole of $A + A$ in at most one point, since $a + x = b + c$ and $u + x = v + w$ give $a + v + w = u + b + c$, and the B3 condition forces $a = u$. If all $n^2$ sums in $A + B$ are distinct, the bound is immediate. Otherwise $a + b = c + d$ for distinct pairs, and translating $B$ by $c - b$ makes $C = B \cap A$ have size $k$ with $2 \le k \le n - 1$; put $D = B \setminus A$, $r = n - k \ge 1$. Then $|A + C| = nk - \binom{k}{2}$, and adding the translates $A + x$, $x \in D$, one at a time, the $j$-th loses at most $1 + (j-1)$ points, so $|A + B| \ge n(n+1)/2 + r(k-1) \ge n(n+1)/2 + n - 2$, because $r(k-1) - (n-2) = (r-1)(k-2) \ge 0$."),
 'B3Rigidity.sharp': ('The sumset gap for B3 sets is sharp',
   "{A : Finset ℤ} (h : B3Rigidity.IsB3 A) (ha : 3 ≤ #A) :\n    ∃ B : Finset ℤ, #B = #A ∧ (∀ t : ℤ, B ≠ A + {t}) ∧\n      #(A + B) = #A * (#A + 1) / 2 + #A - 2",
   r"Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 3$. Then there is a set $B$ of size $n$, not a translate of $A$, with $|A + B| = n(n+1)/2 + n - 2$. (Replace one element $b$ of $A$ by its reflection $2a - b$ in another element $a$.)",
   r"Take distinct $a, b \in A$, $x = 2a - b$, $C = A \setminus \{b\}$, $B = C \cup \{x\}$. Then $x \notin A$, since $x + b = a + a$ would contradict uniqueness of pair sums. $|A + C| = n(n-1) - \binom{n-1}{2} = n(n+1)/2 - 1$. The translate $A + x$ meets $A + C$ at $b + x = a + a$, and in at most one point by the key fact ($x \notin A$), so $|A + B| = n(n+1)/2 - 1 + n - 1$. This exceeds $n(n+1)/2$, so $B$ is not a translate of $A$."),
}
ARGS = {'isB3_iff': '', 'translate_size': ' h t', 'rigidity': ' h hn ha hnt', 'sharp': ' h ha'}
PRE = IMPORT + 'import Definitions.Def_B3Rigidity\n\nopen Finset Pointwise\n\n'

# --- solution body: the source without the definition and the #print lines, all declarations private
body = src.replace(defn, '')
body = re.sub(r'\n#print axioms .*', '', body).rstrip() + '\n'
body = re.sub(r'^theorem ', 'private theorem ', body, flags=re.M)
assert 'sorry' not in body

os.makedirs(os.path.join(S, 'Definitions'), exist_ok=True)
open(os.path.join(S, 'Definitions', 'Def_B3Rigidity.lean'), 'w').write(DEF)
man = {'tag': 'b3-rigidity', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
  'definitions': [{'definition_name': 'B3Rigidity', 'definition_title': 'B3 sets of integers',
    'definition': DEF,
    'natural_language_statement': r'`B3Rigidity.IsB3 A` says that whenever $x + y + z = u + v + w$ with all six elements in the finite set $A \subseteq \mathbb{Z}$, $x$ is one of $u, v, w$. Quantified over all orders, and after cancelling, this is the usual $B_3$ condition: triples with equal sums agree up to permutation (see `B3Rigidity.isB3_iff`).' + '\n\n' + CITE,
    'source': SRC, 'tags': TAGS, 'env': ENV, 'depends_on': []}],
  'theorems': [], 'solutions': []}
for name, (title, sig, nl, expl) in STMTS.items():
    short = name.split('.')[-1]
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_B3Rigidity_{short}.lean'), 'w').write(PRE + stmt + '\n')
    # the source's own theorem is private there; `solution` restates the type and applies it
    sol = (body.replace('import Mathlib.Tactic.Ring\n', 'import Mathlib.Tactic.Ring\nimport Definitions.Def_B3Rigidity\n', 1)
           + f'\nopen Finset Pointwise in\ntheorem solution {sig} :=\n  B3Rigidity.{short}{ARGS[short]}\n')
    open(os.path.join(S, 'Solutions', f'Sol_B3Rigidity_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': PRE,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': short in ('rigidity', 'sharp')})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_B3Rigidity_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' The solution uses only propext, Classical.choice and Quot.sound.',
      'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
