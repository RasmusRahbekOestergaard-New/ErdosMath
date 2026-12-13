"""Write the erdos1056 package: Theorems/ stubs, Solutions/, and upload_manifest.json.
The definition bundle and the prodTree_Ico solution are hand-written (staged/Definitions,
staged/Solutions/Sol_Erdos1056_prodTree_Ico.lean). Run gen_chunks.py first."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
c = json.load(open(os.path.join(here, 'chunks.json')))
p, ms, B, chunks = c['p'], c['ms'], c['boundaries'], c['chunks']
T = 33919633
D = 14  # 64 * 2^14 = 2^20 ≥ every chunk length
NS = 'Erdos1056'
VEC_B = '![' + ', '.join(map(str, B)) + ']'
LIST_M = '[' + ', '.join(map(str, ms)) + ']'
VEC_M = '![' + ', '.join(map(str, ms)) + ']'
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
TAG = 'erdos-1056'
SRC = 'https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056'
DEF_IMPORT = 'import Definitions.Def_Erdos1056'

def fname(n): return n.replace('.', '_')
def stub_import(n): return f'import Theorems.Thm_{fname(n)}'

theorems, solutions = [], []
def add(name, title, nl, preamble, stmt, proof, imports=(), helpers='', target=False):
    """stmt: statement after the name, e.g. ' : True'."""
    full = f'{NS}.{name}'
    pre = preamble.rstrip('\n') + '\n'
    formal = f'theorem {full}{stmt} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_{fname(full)}.lean'), 'w').write(pre + '\n' + formal + '\n')
    sol_pre = pre.replace(DEF_IMPORT, DEF_IMPORT + ''.join('\n' + stub_import(i) for i in imports), 1)
    body = sol_pre + '\n' + (helpers.strip('\n') + '\n\n' if helpers else '') + f'theorem solution{stmt} := by\n' + proof.rstrip('\n') + '\n'
    open(os.path.join(S, 'Solutions', f'Sol_{fname(full)}.lean'), 'w').write(body)
    theorems.append({'theorem_name': full, 'theorem_title': title, 'preamble': pre, 'formal_statement': formal,
                     'natural_language_statement': nl, 'source': SRC, 'tags': [TAG], 'env': ENV, 'private': False,
                     'statement_draft': False, 'is_target': target})
    solutions.append({'theorem_name': full, 'file': f'Solutions/Sol_{fname(full)}.lean', 'proof_type': 'prove',
                      'explanation': EXPL.get(name, 'Kernel computation: the product is evaluated by `decide +kernel` through `prodTree`, using only the standard axioms.'),
                      'imports_theorems': list(imports)})

EXPL = {}
PRE = f'{DEF_IMPORT}\n\nopen Finset\n'

# 1. prodTree_Ico (its solution file is hand-written; only the stub is generated here)
pt_stmt = ''' (p d : ℕ) {a b : ℕ} (hab : a ≤ b) (hd : b - a ≤ 64 * 2 ^ d) :
    (∏ x ∈ Ico a b, x) % p = Erdos1056.prodTree p d a (b - a)'''
pt_sol = open(os.path.join(S, 'Solutions', 'Sol_Erdos1056_prodTree_Ico.lean')).read()
add('prodTree_Ico', 'prodTree computes products of intervals mod p',
    r"""For all $p, d$ and $a \le b$ with $b - a \le 64 \cdot 2^d$,
$$\Big(\prod_{a \le x < b} x\Big) \bmod p = \mathrm{prodTree}(p, d, a, b - a).$$

_Role:_ `prodTree` (in the definition bundle) halves the range until blocks of 64 factors remain and multiplies each block out at once, so the kernel can evaluate products of a million numbers in seconds. This lemma lets every chunk below be checked by `decide +kernel`.""",
    PRE, pt_stmt, '  sorry')
open(os.path.join(S, 'Solutions', 'Sol_Erdos1056_prodTree_Ico.lean'), 'w').write(pt_sol)  # keep hand-written proof
EXPL['prodTree_Ico'] = 'Induction on the depth d, splitting the range with Finset.prod_Ico_consecutive; the 64-factor blocks by ring.'

# 2. chunks
cnames = []
for j, (a, b, r) in enumerate(chunks):
    n = f'chunk_{j:02d}'; cnames.append(f'{NS}.{n}')
    add(n, f'Product of the integers in [{a}, {b}) mod {p}',
        rf"""$$\prod_{{{a} \le x < {b}}} x \equiv {r} \pmod{{{p}}}.$$

_Role:_ piece {j + 1} of {len(chunks)} of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, {B[-1]})$ and never cross an interval boundary.""",
        PRE, f' : (∏ x ∈ Ico {a} {b}, x) % {p} = {r}',
        f'  rw [Erdos1056.prodTree_Ico {p} {D} (by decide) (by decide)]\n  decide +kernel',
        imports=[f'{NS}.prodTree_Ico'])

# helper: chain chunks from cut a to cut b
MS = '''theorem mod_split {p a b c r s : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : (∏ x ∈ Ico a b, x) % p = r)
    (h2 : (∏ x ∈ Ico b c, x) % p = s) : (∏ x ∈ Ico a c, x) % p = r * s % p := by
  rw [← prod_Ico_consecutive _ hab hbc, Nat.mul_mod, h1, h2]'''
def chain(lo, hi, var):
    js = [j for j, (a, b, r) in enumerate(chunks) if lo <= a and b <= hi]
    assert chunks[js[0]][0] == lo and chunks[js[-1]][1] == hi
    lines = [f'  have {var} := {cnames[js[0]]}']
    for j in js[1:]:
        lines.append(f'  have {var} := mod_split (by decide) (by decide) {var} {cnames[j]}')
    return lines, js

# 3. prime
add('prime_p', f'{p} is prime', rf"""$p = {p}$ is prime.""",
    f'import Mathlib.Data.Nat.Prime.Defs\nimport Mathlib.Tactic.NormNum.Prime\n{DEF_IMPORT}\n', f' : Nat.Prime {p}', '  norm_num')
EXPL['prime_p'] = 'norm_num (Mathlib prime certificate extension).'

# 4. sixteen factorials
ivs = []
for k, m in enumerate(ms):
    lines, js = chain(1, m + 1, 'h')
    ivs.append((k, lines, js))
fact_helpers = 'open Nat\n\n' + MS + '\n'
for k, lines, js in ivs:
    m = ms[k]
    fact_helpers += f'\ntheorem fact_{k} : ({m})! % {p} = {T} := by\n' + '\n'.join(lines) + \
        f'\n  rw [← Finset.prod_Ico_id_eq_factorial, show ({m} + 1 : ℕ) = {m + 1} from rfl]\n  exact h.trans (by decide)\n'
FPRE = f'import Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.FinCases\n{DEF_IMPORT}\n\nopen Finset Nat\n'
add('factorials_congruent', f'Sixteen factorials congruent mod {p}',
    rf"""Let $p = {p}$ and $m_0 < \dots < m_{{15}}$ be
$${', '.join(map(str, ms))}.$$
Then $m! \equiv {T} \pmod p$ for each of these 16 numbers $m$.

_Role:_ the 16 equal factorials found by the search for OEIS A060427 a(15); consecutive ones give the 15 intervals of Erdős Problem 1056.""",
    FPRE, f' : ∀ m ∈ ({LIST_M} : List ℕ), m ! % {p} = {T}',
    '  intro m hm\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm\n  rcases hm with ' + ' | '.join(['rfl'] * 16) + '\n' +
    '  exacts [' + ', '.join(f'fact_{k}' for k in range(16)) + ']',
    imports=cnames, helpers=fact_helpers)
EXPL['factorials_congruent'] = 'Each m_i! is the product over [1, m_i + 1), which is assembled from the chunk lemmas with Finset.prod_Ico_consecutive.'

# 5. the witness: 15 intervals
iv_helpers = MS + '\n'
for k in range(15):
    lines, js = chain(B[k], B[k + 1], 'h')
    iv_helpers += f'\ntheorem iv_{k} : (∏ x ∈ Ico {B[k]} {B[k + 1]}, x) ≡ 1 [MOD {p}] := by\n' + '\n'.join(lines) + '\n  exact h.trans (by decide)\n'
WPRE = f'import Mathlib.Data.Nat.Prime.Defs\nimport Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.FinCases\n{DEF_IMPORT}\n\nopen Finset\n'
ivlist = ', '.join(f'[{B[k]}, {B[k+1]})' for k in range(15))
add('witness_k15', 'Fifteen consecutive intervals with product 1 mod 34614961',
    rf"""Let $p = {p}$ and let $b_0 < \dots < b_{{15}}$ be
$${', '.join(map(str, B))}.$$
For each of the 15 consecutive intervals $I_i = [b_i, b_{{i+1}})$,
$$\prod_{{n \in I_i}} n \equiv 1 \pmod p.$$
In the notation of the Formal Conjectures statement: `AllModProdEqualsOne {p} ![b_0, …, b_15]`.

_Role:_ an explicit witness for $k = 15$ in Erdős Problem 1056 (Guy A15). Here $b_i = m_i + 1$, where $m_0 < \dots < m_{{15}}$ are the 16 values with $m_i! \equiv {T} \pmod p$, so the product over $I_i$ is $m_{{i+1}}!/m_i! \equiv 1$. Previously recorded witnesses went up to $k = 14$ ($p = 10428007$, OEIS A060427).""",
    WPRE, f' : Erdos1056.AllModProdEqualsOne {p} {VEC_B}',
    '  intro i\n  fin_cases i\n' + ''.join(f'  · exact iv_{k}\n' for k in range(15)),
    imports=[cnames[j] for j, ch in enumerate(chunks) if ch[0] >= B[0]], helpers=iv_helpers, target=True)
EXPL['witness_k15'] = 'Each interval product is assembled from the chunk lemmas with Finset.prod_Ico_consecutive; the residues multiply to 1 mod p.'

# 6. existence, Formal Conjectures shape, k = 15
add('erdos_1056_k15', 'Erdős Problem 1056 for k = 15',
    r"""There is a prime $p$ and 15 consecutive intervals $I_1, \dots, I_{15}$ such that
$$\prod_{n \in I_i} n \equiv 1 \pmod p \qquad (1 \le i \le 15).$$
This is the statement `erdos_1056` of Formal Conjectures with $k = 15$: there are a prime $p$ and a strictly increasing $b : \mathrm{Fin}\,16 \to \mathbb N$ with `AllModProdEqualsOne p b`.

_Reference:_ Erdős Problem 1056 (Guy, *Unsolved Problems in Number Theory*, A15). Witness: $p = 34614961$, the value a(15) of OEIS A060427.""",
    WPRE, f' :\n    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (15 + 1) → ℕ) (_ : StrictMono boundaries),\n      Erdos1056.AllModProdEqualsOne p boundaries',
    f'  exact ⟨{p}, Erdos1056.prime_p, {VEC_B}, Fin.strictMono_iff_lt_succ.2 (by decide), Erdos1056.witness_k15⟩',
    imports=[f'{NS}.prime_p', f'{NS}.witness_k15'], target=True)
EXPL['erdos_1056_k15'] = 'Combines prime_p and witness_k15; the boundaries are strictly increasing by decide.'

# 7. Noll–Simmons shape, k = 16
add('noll_simmons_k16', 'Sixteen congruent factorials below a prime (Noll–Simmons, k = 16)',
    r"""There is a prime $p$ and $q_1 < \dots < q_{16} < p$ with
$$q_1! \equiv q_2! \equiv \dots \equiv q_{16}! \pmod p.$$
This is the statement inside `erdos_1056.variants.noll_simmons` of Formal Conjectures, for $k = 16$.

_Reference:_ Noll and Simmons, as reported in Guy A15. Witness: $p = 34614961$, with the 16 values of `factorials_congruent`.""",
    WPRE + 'open Nat\n', f' :\n    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 16 → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),\n      ∀ i j : Fin 16, (Q i)! ≡ (Q j)! [MOD p]',
    f'  refine ⟨{p}, Erdos1056.prime_p, {VEC_M}, Fin.strictMono_iff_lt_succ.2 (by decide), by decide, ?_⟩\n  have hQ : ∀ i, ({VEC_M} : Fin 16 → ℕ) i ∈ ({LIST_M} : List ℕ) := by decide\n  intro i j\n  exact (Erdos1056.factorials_congruent _ (hQ i)).trans (Erdos1056.factorials_congruent _ (hQ j)).symm',
    imports=[f'{NS}.prime_p', f'{NS}.factorials_congruent'], target=True)
EXPL['noll_simmons_k16'] = 'Combines prime_p and factorials_congruent.'

defn = open(os.path.join(S, 'Definitions', 'Def_Erdos1056.lean')).read()
man = {'tag': TAG, 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [{'definition_name': 'Erdos1056', 'definition_title': 'Erdős Problem 1056: interval products mod p, and a fast product for the kernel',
                        'definition': defn,
                        'natural_language_statement': r"""- `AllModProdEqualsOne p b` (as in Formal Conjectures): for the consecutive intervals $[b_i, b_{i+1})$, $0 \le i < k$, every product $\prod_{n \in [b_i, b_{i+1})} n$ is $\equiv 1 \pmod p$.
- `slowProd p a n` is $a(a+1)\cdots(a+n-1) \bmod p$, one factor at a time.
- `prodTree p d a n` is the same product for $n \le 64 \cdot 2^d$, computed by halving the range down to blocks of 64 factors; it exists so that the Lean kernel can check large products quickly.""",
                        'source': SRC, 'tags': [TAG], 'env': ENV, 'depends_on': []}],
       'theorems': theorems, 'solutions': solutions}
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print(len(theorems), 'theorems')
