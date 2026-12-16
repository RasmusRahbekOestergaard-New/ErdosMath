#!/usr/bin/env python3
"""Cut OEIS/A227244/A227244.lean into Prove2Me items and write upload_manifest.json.

No definitions are uploaded: every statement is written out with `Nat.minFac` of
(2^(2^k) + 1) * 2^(2^(2^k)) - 1. Each public theorem gets a statement file and a self-contained
solution: the whole source without its #print lines, every theorem made private, and a final
`theorem solution` with the exact statement type (the source's `a` and `term` unfold to it)."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
SRC_FILE = os.path.join(here, '..', '..', 'OEIS', 'A227244', 'A227244.lean')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Chai Wah Wu, Conjectures 1-4 in OEIS A227244 (Jul 10 2026), https://oeis.org/A227244"
TAGS = ['oeis-a227244']
CITE = ("Source: OEIS [A227244](https://oeis.org/A227244), $a(k)$ = smallest prime factor of $G_k = (2^{2^k}+1)\\,2^{2^{2^k}}-1$; "
        "Conjectures 1 to 4 there (Chai Wah Wu, 10 July 2026) state $a(20n+16) = 101$, $a(220n+8) = 47$, "
        "$a(72n+32) = 149$ when $72n+32$ is not covered by Conjectures 1 and 2, and $a(168n+43) = 59$ when $n \\not\\equiv 26 \\pmod{55}$. "
        "Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every odd divisor $3 \\le d \\le 149$, "
        "evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). "
        "This is not the first proof: H. Ma and W. Zhang's preprint (Zenodo, doi:10.5281/zenodo.24410622, November 2026) "
        "gives the same exact values, including the excluded classes.")
IMPORT = 'import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Data.Nat.ModEq\n'
PRE = 'import Mathlib.Data.Nat.Prime.Basic\n\n'
src = open(SRC_FILE, encoding='utf-8').read()
G = lambda k: f'((2 ^ (2 ^ ({k})) + 1) * 2 ^ (2 ^ (2 ^ ({k}))) - 1 : ℕ)'

TABLE = ("(d = 11 ∧ k % 4 = 1) ∨ (d = 23 ∧ k % 20 = 5) ∨\n      (d = 47 ∧ (k % 110 = 8 ∨ k % 110 = 11)) ∨\n"
         "      (d = 59 ∧ (k % 84 = 21 ∨ k % 84 = 43)) ∨\n      (d = 101 ∧ k % 20 = 16) ∨ (d = 107 ∧ k % 156 = 43) ∨\n"
         "      (d = 139 ∧ k % 110 = 7) ∨ (d = 149 ∧ k % 36 = 32)")
NOTE = "**Formalization Note** The least prime factor is `Nat.minFac`, which for a number at least 2 is its smallest prime divisor."
DEFN = "For $k \\ge 0$ let $G_k = (2^{2^k}+1)\\,2^{2^{2^k}}-1$ and let $a(k)$ be its least prime factor (OEIS A227244)."
EXPL_CORE = ("Every $G_k$ is odd. For an odd modulus $d$ and a proposed exponent period $t$ with $2^t \\equiv 1 \\pmod d$, "
             "$d \\mid G_k$ iff $(x+1)\\,2^{y} \\equiv 1 \\pmod d$, where $x = 2^{2^k} \\bmod d$ and $y = 2^{2^k} \\bmod t$; both coordinates "
             "advance by squaring. From $k = 8$ the pair is followed for a proposed return time $L$, and the certificate checks $2^t \\bmod d = 1$, "
             "that both coordinates really return after $L$ squarings, and, along one period, exactly which steps give a divisor. "
             "This is done for every odd $d \\le 149$ and evaluated by the Lean kernel with `decide +kernel` (a few seconds). "
             "The result is the table in `A227244.divisor_table`: for $k \\ge 8$ the only odd $d \\le 149$ dividing $G_k$ are 11, 23, 47, 59, 101, 107, 139, 149, "
             "each on stated residue classes. ")
STMTS = {
 'divisor_table': ('Odd divisors up to 149 of $(2^{2^k}+1)2^{2^{2^k}}-1$',
   f"(k d : ℕ) (hk : 8 ≤ k) (lo : 1 < d) (hi : d ≤ 149) (odd : d % 2 = 1) :\n    d ∣ {G('k')} ↔\n      {TABLE}",
   'k d hk lo hi odd',
   DEFN + " For $k \\ge 8$ and odd $1 < d \\le 149$, $d \\mid G_k$ holds exactly when $d = 11, k \\equiv 1 \\ (4)$; $d = 23, k \\equiv 5 \\ (20)$; "
   "$d = 47, k \\equiv 8, 11 \\ (110)$; $d = 59, k \\equiv 21, 43 \\ (84)$; $d = 101, k \\equiv 16 \\ (20)$; $d = 107, k \\equiv 43 \\ (156)$; "
   "$d = 139, k \\equiv 7 \\ (110)$; or $d = 149, k \\equiv 32 \\ (36)$.",
   EXPL_CORE, False),
 'conjecture1': ("Wu's Conjecture 1 for OEIS A227244: $a(20n+16) = 101$",
   f"(n : ℕ) :\n    {G('20 * n + 16')}.minFac = 101", 'n',
   DEFN + " For every $n \\ge 0$, $a(20n+16) = 101$.\n\n" + NOTE,
   EXPL_CORE + "For $k = 20n+16$ the 101 row always applies, and $k \\equiv 0 \\pmod 4$, $k \\equiv 6 \\pmod{10}$ rule out the rows of 11, 23, 47, 59.", True),
 'conjecture2': ("Wu's Conjecture 2 for OEIS A227244: $a(220n+8) = 47$",
   f"(n : ℕ) :\n    {G('220 * n + 8')}.minFac = 47", 'n',
   DEFN + " For every $n \\ge 0$, $a(220n+8) = 47$.\n\n" + NOTE,
   EXPL_CORE + "For $k = 220n+8$ the 47 row applies ($k \\equiv 8 \\pmod{110}$) and $k \\equiv 0 \\pmod 4$ rules out 11 and 23.", True),
 'conjecture3': ("Wu's Conjecture 3 for OEIS A227244: $a(72n+32) = 149$ outside Conjectures 1 and 2",
   f"(n : ℕ)\n    (h1 : ∀ j : ℕ, 72 * n + 32 ≠ 20 * j + 16)\n    (h2 : ∀ j : ℕ, 72 * n + 32 ≠ 220 * j + 8) :\n    {G('72 * n + 32')}.minFac = 149",
   'n h1 h2',
   DEFN + " If $n \\ge 0$ and $72n+32$ lies in neither progression $20j+16$ nor $220j+8$ (the indices covered by Conjectures 1 and 2), then $a(72n+32) = 149$. "
   "Wu's wording is that $a(72n+32) = 149$ when $a(72n+32)$ is not covered by Conjectures 1 and 2; this formalizes it as the index lying outside both progressions. "
   "See `A227244.third_complete` for the value on every $n$.\n\n" + NOTE,
   EXPL_CORE + "For $k = 72n+32$ the 149 row always applies; $k \\equiv 0 \\pmod 4$ leaves only the 47 and 101 rows below 149, and these happen exactly when $k$ is in the progression $220j+8$ or $20j+16$.", True),
 'conjecture4': ("Wu's Conjecture 4 for OEIS A227244: $a(168n+43) = 59$ for $n \\not\\equiv 26 \\pmod{55}$",
   f"(n : ℕ) (hn : n % 55 ≠ 26) :\n    {G('168 * n + 43')}.minFac = 59", 'n hn',
   DEFN + " If $n \\ge 0$ and $n \\not\\equiv 26 \\pmod{55}$, then $a(168n+43) = 59$. See `A227244.fourth_complete` for the excluded class.\n\n" + NOTE,
   EXPL_CORE + "For $k = 168n+43$ the 59 row always applies ($k \\equiv 43 \\pmod{84}$), $k \\equiv 3 \\pmod 4$ rules out 11 and 23, and the 47 row needs $k \\equiv 11 \\pmod{110}$, i.e. $n \\equiv 26 \\pmod{55}$.", True),
 'third_complete': ('Least prime factor of $G_{72n+32}$ for every $n$: 101, 47 or 149',
   f"(n : ℕ) :\n    {G('72 * n + 32')}.minFac =\n      if n % 5 = 2 then 101 else if n % 55 = 18 then 47 else 149", 'n',
   DEFN + " For every $n \\ge 0$, $a(72n+32) = 101$ if $n \\equiv 2 \\pmod 5$, $47$ if $n \\equiv 18 \\pmod{55}$, and $149$ otherwise. "
   "This settles Wu's Conjecture 3 together with both classes it excludes.\n\n" + NOTE,
   EXPL_CORE + "If $n \\equiv 2 \\pmod 5$ then $72n+32 = 20(18\\lfloor n/5\\rfloor+8)+16$ and Conjecture 1 applies; if $n \\equiv 18 \\pmod{55}$ then $72n+32 = 220(18\\lfloor n/55\\rfloor+6)+8$ and Conjecture 2 applies; otherwise Conjecture 3 applies.", True),
 'fourth_complete': ('Least prime factor of $G_{168n+43}$ for every $n$: 47 or 59',
   f"(n : ℕ) :\n    {G('168 * n + 43')}.minFac = if n % 55 = 26 then 47 else 59", 'n',
   DEFN + " For every $n \\ge 0$, $a(168n+43) = 47$ if $n \\equiv 26 \\pmod{55}$ and $59$ otherwise. "
   "This settles Wu's Conjecture 4 together with the class it excludes.\n\n" + NOTE,
   EXPL_CORE + "On $n \\equiv 26 \\pmod{55}$ one has $168n+43 \\equiv 11 \\pmod{110}$, so 47 divides, and $k \\equiv 3 \\pmod 4$ rules out 11 and 23; otherwise Conjecture 4 applies.", True),
}

body = re.sub(r'\n#print axioms .*', '', src).rstrip() + '\n'
body = re.sub(r'^theorem ', 'private theorem ', body, flags=re.M)
assert 'sorry' not in body and 'native_decide' not in body and body.startswith(IMPORT)

man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
for short, (title, sig, args, nl, expl, target) in STMTS.items():
    name = f'A227244.{short}'
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_A227244_{short}.lean'), 'w').write(PRE + stmt + '\n')
    sol = body + f'\ntheorem solution {sig} :=\n  A227244.{short} {args}\n'
    open(os.path.join(S, 'Solutions', f'Sol_A227244_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': PRE,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': target})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_A227244_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' Proof by Rasmus Østergaard, with assistance from ChatGPT. '
      'The solution uses only propext, Classical.choice and Quot.sound.', 'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
