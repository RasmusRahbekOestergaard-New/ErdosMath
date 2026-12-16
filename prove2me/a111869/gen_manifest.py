#!/usr/bin/env python3
"""Cut OEIS/A111869/A111869.lean into Prove2Me items and write upload_manifest.json.

No definitions are uploaded: every statement is written out with `IsLeast` (or a plain bound) over
{k | 0 < k ∧ m ∣ Nat.centralBinom k}. Each solution is the whole source without its #print lines,
with its namespace renamed to A111869Proof (so no solution declares its target's own name), a
small bridge from the source's `firstIndex` to `IsLeast`, and a final `theorem solution`."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
SRC_FILE = os.path.join(here, '..', '..', 'OEIS', 'A111869', 'A111869.lean')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "David A. Corneth, conjectures in OEIS A111869 (Aug 15 2025), https://oeis.org/A111869"
TAGS = ['oeis-a111869']
IMPORT = 'import Mathlib.Data.Nat.Choose.Factorization\n'
PRE = 'import Mathlib.Data.Nat.Choose.Central\nimport Mathlib.Data.Nat.Prime.Basic\n\n'
CITE = ("Source: OEIS [A111869](https://oeis.org/A111869), $a(n)$ = least $k \\ge 1$ with $n^2 \\mid \\binom{2k}{k}$. "
        "David A. Corneth (15 August 2025) conjectured there that $a(p) = (p^2+1)/2$ for odd primes $p$ (Conjecture 1), "
        "a lower bound for $a(n)$ from the largest prime factor of $n$ (Conjecture 2), and $a(2^r) = 4^r - 1$ (Conjecture 3). "
        "Proof by Rasmus Østergaard, with assistance from ChatGPT, from mathlib's Kummer formula `Nat.factorization_choose`. "
        "Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve, open-math-agents PR 14572).")
KUMMER = ("By Kummer's theorem (mathlib's `Nat.factorization_choose`) the exponent of a prime $p$ in $\\binom{2k}{k}$ is the number of "
          "$i \\ge 1$ with $2(k \\bmod p^i) \\ge p^i$, and these $i$ satisfy $p^i \\le 2k$. So $p^r \\mid \\binom{2k}{k}$ forces $p^r \\le 2k$. "
          "Conversely, if $p^r \\mid m$ then $k = m - 1$ has $k \\bmod p^i = p^i - 1$ for $i \\le r$, so every such $m$ has a witness. ")
ODD = ("For odd $p$, $k = (p^r+1)/2$ gives $2(k \\bmod p^i) = p^i + 1$ for $1 \\le i \\le r$, so all $r$ carries occur and the lower bound $2k \\ge p^r$ is attained. ")
BIN = ("For $p = 2$ and $k < 2^r$, Kummer's count forces the first $r$ binary digits of $k$ to be 1, so $k \\ge 2^r - 1$; and $k = 2^r - 1$ works. ")
LEAST = lambda m: f'IsLeast {{k : ℕ | 0 < k ∧ {m} ∣ k.centralBinom}}'
STMTS = {
 'odd_prime_power_threshold': ('Least $k$ with $p^r \\mid \\binom{2k}{k}$ for an odd prime $p$: $(p^r+1)/2$',
   f'(p r : ℕ) (hp : p.Prime) (ho : p ≠ 2) :\n    {LEAST("p ^ r")} (p ^ r / 2 + 1)',
   '(n := p ^ r) (Nat.pow_pos hp.pos) (A111869Proof.odd_prime_power hp ho r)',
   'For an odd prime $p$ and $r \\ge 0$, the least $k \\ge 1$ with $p^r \\mid \\binom{2k}{k}$ is $\\lfloor p^r/2 \\rfloor + 1 = (p^r+1)/2$.',
   KUMMER + ODD, False),
 'binary_threshold': ('Least $k$ with $2^r \\mid \\binom{2k}{k}$: $2^r - 1$',
   f'(r : ℕ) (hr : 0 < r) :\n    {LEAST("2 ^ r")} (2 ^ r - 1)',
   '(n := 2 ^ r) (Nat.pow_pos (by decide)) (A111869Proof.binary_power hr)',
   'For $r \\ge 1$, the least $k \\ge 1$ with $2^r \\mid \\binom{2k}{k}$ is $2^r - 1$.',
   KUMMER + BIN, False),
 'conjecture1': ("Corneth's Conjecture 1 for OEIS A111869: $a(p) = (p^2+1)/2$",
   f'(p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :\n    {LEAST("p ^ 2")} ((p ^ 2 - 1) / 2 + 1)',
   '(n := p) hp.pos (A111869Proof.conjecture1 hp ho)',
   'For every odd prime $p$, $a(p) = (p^2+1)/2$: the least $k \\ge 1$ with $p^2 \\mid \\binom{2k}{k}$ is $(p^2-1)/2 + 1$.',
   KUMMER + ODD + 'Take $r = 2$.', True),
 'conjecture2': ("Prime-power lower bound for OEIS A111869 (Corneth's Conjecture 2)",
   '(n p r k : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ^ r ∣ n) (hk : 0 < k)\n    (h : n ^ 2 ∣ k.centralBinom) :\n    (p ^ (2 * r) - 1) / 2 + 1 ≤ k',
   None,
   'If $p$ is a prime, $p^r \\mid n$ with $n \\ge 1$, and $k \\ge 1$ has $n^2 \\mid \\binom{2k}{k}$, then $k \\ge (p^{2r}-1)/2 + 1$. '
   'Hence $a(n) \\ge (p^{2r}-1)/2 + 1$ for every prime power $p^r$ dividing $n$; with $p$ the largest prime factor of $n$ and $r = 1$ this is the bound $a(n) \\ge (p^2+1)/2$.',
   KUMMER + 'Since $p^{2r} \\mid n^2 \\mid \\binom{2k}{k}$, $p^{2r} \\le 2k$, which is the claim.', True),
 'conjecture3': ("Corneth's Conjecture 3 for OEIS A111869: $a(2^r) = 4^r - 1$",
   f'(r : ℕ) (hr : 0 < r) :\n    {LEAST("(2 ^ r) ^ 2")} (4 ^ r - 1)',
   '(n := (2 ^ r) ^ 2) (Nat.pow_pos (Nat.pow_pos (by decide))) (A111869Proof.conjecture3 hr)',
   'For every $r \\ge 1$, $a(2^r) = 4^r - 1$: the least $k \\ge 1$ with $4^r \\mid \\binom{2k}{k}$ is $4^r - 1$.',
   KUMMER + BIN + 'Apply this with $2r$ in place of $r$.', True),
 'example96': ('$a(96) = 1023$ in OEIS A111869',
   f': {LEAST("96 ^ 2")} 1023',
   '(n := 96 ^ 2) (by decide) A111869Proof.example96',
   'The least $k \\ge 1$ with $96^2 \\mid \\binom{2k}{k}$ is $1023$.',
   KUMMER + 'Since $2^5 \\mid 96$, the binary threshold gives $a(96) \\ge 4^5 - 1 = 1023$. At $k = 1023$ the ten low binary digits are 1, so $2^{10}$ divides, '
   'and $3^3 \\mid \\binom{2046}{1023}$ by Kummer\'s count (checked by `decide`), so $96^2 = 2^{10} \\cdot 3^2$ divides.', False),
}

body = re.sub(r'\n#print axioms .*', '', open(SRC_FILE, encoding='utf-8').read()).rstrip() + '\n'
assert 'sorry' not in body and 'native_decide' not in body and body.startswith(IMPORT)
body = body.replace('namespace A111869\n', 'namespace A111869Proof\n').replace('end A111869\n', 'end A111869Proof\n')
assert not re.search(r'A111869\.\w', body)
# firstIndex (n) = v gives IsLeast; `a m` unfolds to firstIndex (m^2).
BRIDGE = ('\ntheorem A111869Proof.toLeast {n v : ℕ} (hn : 0 < n) (h : A111869Proof.firstIndex n = v) :\n'
          '    IsLeast {k : ℕ | 0 < k ∧ n ∣ k.centralBinom} v := by\n'
          '  subst h\n'
          '  exact ⟨A111869Proof.spec hn, fun k hk => A111869Proof.minimal hn hk.1 hk.2⟩\n')
BRIDGE_A = ('\ntheorem A111869Proof.toLeastA {m v : ℕ} (hm : 0 < m) (h : A111869Proof.a m = v) :\n'
            '    IsLeast {k : ℕ | 0 < k ∧ m ^ 2 ∣ k.centralBinom} v :=\n'
            '  A111869Proof.toLeast (Nat.pow_pos hm) h\n')
man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
for d in ('Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
for short, (title, sig, args, nl, expl, target) in STMTS.items():
    name = f'A111869.{short}'
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_A111869_{short}.lean'), 'w').write(PRE + stmt + '\n')
    if short == 'conjecture2':
        proof = ('by\n  have hs : 0 < A111869Proof.firstIndex (n ^ 2) := (A111869Proof.spec (Nat.pow_pos hn)).1\n'
                 '  have hl := A111869Proof.conjecture2 hn hp hd\n'
                 '  have hm := A111869Proof.minimal (Nat.pow_pos hn) hk h\n'
                 '  unfold A111869Proof.a at hl\n  omega')
    elif short in ('odd_prime_power_threshold', 'binary_threshold'):
        proof = f'\n  A111869Proof.toLeast {args}'
    elif short == 'conjecture3':
        proof = ('by\n  have h := A111869Proof.toLeastA (m := 2 ^ r) (Nat.pow_pos (by decide)) (A111869Proof.conjecture3 hr)\n  exact h')
    elif short == 'example96':
        proof = '\n  A111869Proof.toLeastA (m := 96) (by decide) A111869Proof.example96'
    else:  # conjecture1
        proof = '\n  A111869Proof.toLeastA (m := p) hp.pos (A111869Proof.conjecture1 hp ho)'
    sol = body + BRIDGE + BRIDGE_A + f'\ntheorem solution {sig} :={proof}\n'
    open(os.path.join(S, 'Solutions', f'Sol_A111869_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': PRE,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': target})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_A111869_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' Proof by Rasmus Østergaard, with assistance from ChatGPT. '
      'The solution uses only propext, Classical.choice and Quot.sound.', 'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
