#!/usr/bin/env python3
"""Cut LonelyRunner/LonelyShift/LonelyShift.lean into Prove2Me items and write upload_manifest.json.

The three definitions (Lonely, cls, exampleSpeeds) go into one bundle Definitions/Def_LonelyShift.lean.
Each public theorem gets a statement file and a self-contained solution: the source with the definitions
removed (they come from the import), every theorem made private, the #print axioms lines dropped, and a
final `theorem solution` with the exact statement type that applies the source theorem."""
import json, os, re
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
SRC_FILE = os.path.join(here, '..', '..', 'LonelyRunner', 'LonelyShift', 'LonelyShift.lean')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026"
TAGS = ['lonely-runner']
CITE = ('Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). '
        'These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like '
        'at a prime modulus $q$ with $k < q \\le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, '
        'which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). '
        'For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.')
IMPORT = ('import Mathlib.Data.Real.Basic\nimport Mathlib.Data.ZMod.Basic\nimport Mathlib.Tactic.Linarith\n'
          'import Mathlib.Tactic.FieldSimp\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.Positivity\n')
src = open(SRC_FILE, encoding='utf-8').read()
assert src.startswith(IMPORT)

lonely = re.search(r'/-- A common positive time.*?\|\(v : ℝ\)\*t - z\|\n', src, re.S).group(0)
cls = re.search(r'/-- The two opposite nonzero residues.*?min \(v%q\) \(q-v%q\)\n', src, re.S).group(0)
ex = re.search(r'/-- The nearby-grid search is incomplete.*?\{10,48.*?\}\n', src, re.S).group(0)
DEF = IMPORT + '\nnamespace LonelyShift\n\n' + lonely + '\n' + cls + '\n' + ex + '\nend LonelyShift\n'

L, C, E = 'LonelyShift.Lonely', 'LonelyShift.cls', 'LonelyShift.exampleSpeeds'
NQ = '(hn : ∀ v ∈ S, ¬ q ∣ v)'
MX = '(hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)'
UQ = f'(unique : ∀ v ∈ S, {C} q v = {C} q M → v = M)'
FL = f'(fail : ¬ {L} k S)'
# name: (title, signature, args, target?, natural-language statement, explanation)
STMTS = {
 'witness': ('A rational time certifies loneliness',
   f"{{k q a M b : ℕ}} {{S : Finset ℕ}} (hk : 0 < k) (hq : 0 < q) (hm : 0 < M)\n    (hn : 0 < a*k*M+b)\n    (bounds : ∀ v ∈ S, q*M ≤ (v*a%q)*k*M+b*v ∧\n      (v*a%q)*k*M+b*v+q*M ≤ q*k*M) : {L} k S",
   'hk hq hm hn bounds', False,
   r"Let $S$ be a finite set of positive integer speeds, $k \ge 1$, and $q, M \ge 1$, $a, b \ge 0$ with $akM + b > 0$. Write $r_v = va \bmod q$. If $qM \le r_v kM + bv$ and $r_v kM + bv + qM \le qkM$ for every $v \in S$, then the time $t = (akM + b)/(qkM)$ has $\|vt\| \ge 1/k$ for all $v \in S$. Here `Lonely k S` means some $t > 0$ has $|vt - z| \ge 1/k$ for all $v \in S$ and integers $z$.",
   r"With $j = \lfloor va/q \rfloor$, $vt = j + (r_v kM + bv)/(qkM)$, and the two inequalities say exactly that the fractional part lies in $[1/k, 1 - 1/k]$. A point $x$ with $j + 1/k \le x \le j + 1 - 1/k$ is at distance at least $1/k$ from every integer (split on $z \le j$ or $z \ge j+1$)."),
 'coverage': ('A failing instance covers every signed residue class',
   f"{{k q : ℕ}} {{S : Finset ℕ}} (hp : q.Prime) (hb : q ≤ 2*k) {NQ}\n    {FL} :\n    Finset.Icc 1 ((q-1)/2) ⊆ S.image ({C} q)",
   'hp hb hn fail', True,
   r"Let $q \le 2k$ be prime and suppose no speed in $S$ is divisible by $q$. If no time is lonely, then every class $\{b, -b\} \bmod q$ with $1 \le b \le (q-1)/2$ contains a speed. (`cls q v` $= \min(v \bmod q,\ q - v \bmod q)$ names the class of $v$.)",
   r"If the class of $b$ is missing, take $a$ with $ab \equiv 1 \pmod q$ and the time $a/q$. A speed $v$ has $va \equiv \pm 1$ only if $v \equiv \pm b$, and $va \not\equiv 0$ since $q \nmid v$; so every $va \bmod q$ lies in $[2, q-2]$ and every distance is at least $2/q \ge 1/k$ (via `witness` with $M = 1$, $b = 0$)."),
 'obstruction': ('Shifting off the grid forces a blocker in the class -2M',
   f"{{k q M : ℕ}} {{S : Finset ℕ}} (hk2 : 2 ≤ k) (hp : q.Prime) (hk : k < q) (hu : q ≤ 2*k)\n    {NQ} {MX}\n    {UQ} {FL} :\n    ∃ v ∈ S, q ∣ v + 2*M ∧ (2*k-q)*M < (q-k)*v",
   'hk2 hp hk hu hn hm hmax unique fail', False,
   r"Let $k < q \le 2k$ with $q$ prime, $k \ge 2$, no speed divisible by $q$, and let $M = \max S$ be the only speed in its signed class mod $q$. If no time is lonely, some $v \in S$ has $v \equiv -2M \pmod q$ and $(2k - q)M < (q - k)v$.",
   r"Take $aM \equiv 1 \pmod q$ and move from $a/q$ to $t = a/q + (q-k)/(kqM)$, which puts $M$ exactly at distance $1/k$. Every other speed starts at $r/q$ with $2 \le r \le q-2$ and moves forward by at most $(q-k)/(kq)$. For $r \le q-3$ it stays below $1 - 1/k$; only $r = q-2$, i.e. $v \equiv -2M$, can cross, and that needs $(q-k)v > (2k-q)M$. If no such $v$ exists, `witness` with $b = q - k$ shows $t$ is lonely."),
 'endpoint_injective': ('At q = 2k-1 each signed class has exactly one speed',
   f"{{k q : ℕ}} {{S : Finset ℕ}} (hp : q.Prime) (hq : q+1 = 2*k) (hc : S.card ≤ k-1)\n    {NQ} {FL} :\n    Set.InjOn ({C} q) (↑S : Set ℕ)",
   'hp hq hc hn fail', False,
   r"If $q = 2k - 1$ is prime, $|S| \le k - 1$, no speed is divisible by $q$ and no time is lonely, then distinct speeds lie in distinct signed classes mod $q$.",
   r"By `coverage` the $k - 1$ classes are all hit by at most $k - 1$ speeds, so the class map is injective on $S$."),
 'endpoint': ('Failure at q = 2k-1 forces a large speed in the class -2M',
   f"{{k q M : ℕ}} {{S : Finset ℕ}} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)\n    (hc : S.card ≤ k-1) {NQ}\n    {MX} {FL} :\n    ∃ v ∈ S, q ∣ v + 2*M ∧ M < (k-1)*v",
   'hk hp hq hc hn hm hmax fail', True,
   r"Let $q = 2k - 1$ be prime, $|S| \le k - 1$, no speed divisible by $q$, and $M = \max S$. If no time is lonely, then every signed class mod $q$ has exactly one speed, and some $v \in S$ has $v \equiv -2M \pmod q$ and $(k - 1)v > M$.",
   r"`endpoint_injective` gives uniqueness of $M$ in its class, and `obstruction` with $2k - q = 1$, $q - k = k - 1$ gives the blocker."),
 'smallPrime': ('No failure at a prime with k < q and 2q <= 3k when the top speed is alone in its class',
   f"{{k q M : ℕ}} {{S : Finset ℕ}} (hk : 2 ≤ k) (hp : q.Prime) (hlo : k < q) (hu : 2*q ≤ 3*k)\n    {NQ} {MX}\n    {UQ} : {L} k S",
   'hk hp hlo hu hn hm hmax unique', True,
   r"If $q$ is prime with $k < q$ and $2q \le 3k$, $k \ge 2$, no speed is divisible by $q$, and $M = \max S$ is the only speed in its signed class mod $q$, then some time is lonely.",
   r"Otherwise `obstruction` gives $v \le M$ with $(2k-q)M < (q-k)v$, but $q - k \le 2k - q$ when $2q \le 3k$."),
 'sixteen': ('A sufficient test for sixteen runners',
   f"{{M : ℕ}} {{S : Finset ℕ}} (hc : S.card ≤ 15) (hn : ∀ v ∈ S, ¬ 31 ∣ v)\n    {MX}\n    (exclude : ∀ v ∈ S, 31 ∣ v + 2*M → 15*v ≤ M) : {L} 16 S",
   'hc hn hm hmax exclude', True,
   r"For sixteen runners ($k = 16$, at most 15 speeds): if no speed is divisible by 31 and every speed $v \equiv -2M \pmod{31}$ (with $M = \max S$) satisfies $15v \le M$, then some time is lonely. This settles only the instances meeting these two conditions, not the sixteen-runner case.",
   r"`endpoint` with $k = 16$, $q = 31$."),
 'pivot': ('A sufficient condition with any speed as pivot',
   f"{{k q a u : ℕ}} {{S : Finset ℕ}} (hk : 0 < k) (hlo : k < q) (hu : q ≤ 2*k) (pos : 0 < u)\n    (nonzero : ∀ v ∈ S, 0 < v*a%q)\n    (first : ∀ v ∈ S, v*a%q = 1 → u ≤ v)\n    (budget : ∀ v ∈ S, (q-k)*v + q*u ≤ (q-v*a%q)*k*u) : {L} k S",
   'hk hlo hu pos nonzero first budget', False,
   r"Let $k < q \le 2k$ ($q$ need not be prime), $a \ge 0$, $u \ge 1$, and $r_v = va \bmod q$. If every $r_v$ is nonzero, every $v$ with $r_v = 1$ has $v \ge u$, and $(q-k)v + qu \le (q - r_v)ku$ for all $v \in S$, then some time is lonely.",
   r"Use the time $a/q + (q-k)/(kqu)$ in `witness` with $M = u$, $b = q - k$: speeds with $r_v = 1$ reach the lower boundary $1/k$ because $v \ge u$, speeds with $r_v \ge 2$ start above it, and the budget inequality is exactly the upper boundary condition multiplied by $kqu$."),
 'all_pivots': ('At q = 2k-1 every pivot has a violating speed in a failing instance',
   f"{{k q u : ℕ}} {{S : Finset ℕ}} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)\n    (hc : S.card ≤ k-1) {NQ}\n    (hu : u ∈ S) {FL} :\n    ∃ a : ℕ, a < q ∧ u*a%q = 1 ∧ ∃ v ∈ S,\n      (q-v*a%q)*k*u < (q-k)*v + q*u",
   'hk hp hq hc hn hu fail', False,
   r"Let $q = 2k - 1$ be prime, $|S| \le k - 1$, no speed divisible by $q$, and $u \in S$. If no time is lonely, then with $a$ the inverse of $u$ mod $q$ some $v \in S$ violates the budget of `pivot`: $(q - r_v)ku < (q-k)v + qu$.",
   r"Otherwise `pivot` applies: $r_v \ne 0$ as $q \nmid v$, and $r_v = 1$ forces $v$ into the class of $u$, so $v = u$ by `endpoint_injective`."),
 'example_grid': ('Sixteen runners: every pivot shift fails on one example',
   f": {E}.card = 15 ∧ (∀ v ∈ {E}, ¬31 ∣ v) ∧\n    ({E}.image ({C} 31)).card = 15 ∧\n    ∀ u ∈ {E}, ∀ a : Fin 31, u*a.val%31 = 1 →\n      ∃ v ∈ {E}, let r := v*(16*u*a.val+15) % (31*16*u)\n                          r < 31*u ∨ 15*31*u < r",
   '', True,
   r"The 15 speeds $S = \{10, 48, 51, 58, 59, 92, 98, 171, 178, 195, 198, 199, 219, 224, 304\}$ are not divisible by 31 and hit all 15 signed classes mod 31, and for every pivot $u \in S$ with inverse $a_u$ the time $t_u = (16ua_u + 15)/(31 \cdot 16u)$ puts some speed strictly closer than $1/16$ to the origin. So the pivot test at $q = 31$ cannot settle this instance.",
   r"A finite check by `decide +kernel`, reducing each numerator $v(16ua_u + 15)$ modulo $31 \cdot 16u$."),
 'example_lonely': ('The same example is lonely',
   f": {L} 16 {E}", '', True,
   r"The 15-speed example of `example_grid` does have a lonely time for sixteen runners: $t = 3/20$ keeps every speed at distance at least $3/20 > 1/16$. So failure of every pivot shift at $q = 31$ does not mean failure of loneliness.",
   r"`witness` with $q = 20$, $a = 3$, $M = 1$, $b = 0$, and the residue bounds checked by `decide +kernel`."),
}

body = src.replace(lonely, '').replace(cls, '').replace(ex, '')
body = re.sub(r'\n#print axioms .*', '', body).rstrip() + '\n'
body = re.sub(r'^theorem ', 'private theorem ', body, flags=re.M)
body = body.replace(IMPORT, IMPORT + 'import Definitions.Def_LonelyShift\n', 1)
assert 'sorry' not in body and 'def Lonely' not in body and 'def cls' not in body and 'def exampleSpeeds' not in body
PRE = IMPORT + 'import Definitions.Def_LonelyShift\n\n'

for d in ('Definitions', 'Theorems', 'Solutions'): os.makedirs(os.path.join(S, d), exist_ok=True)
open(os.path.join(S, 'Definitions', 'Def_LonelyShift.lean'), 'w').write(DEF)
man = {'tag': 'lonely-runner', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
  'definitions': [{'definition_name': 'LonelyShift', 'definition_title': 'Lonely times for integer speeds, signed residue classes, and a 15-speed example',
    'definition': DEF,
    'natural_language_statement': (r"`LonelyShift.Lonely k S`: for a finite set $S$ of positive integer relative speeds, some $t > 0$ has $|vt - z| \ge 1/k$ for every $v \in S$ and every integer $z$ (the Lonely Runner property with $k$ runners counting the stationary one). "
       r"`LonelyShift.cls q v` $= \min(v \bmod q,\ q - v \bmod q)$, the signed residue class $\{b, -b\}$ of $v$ mod $q$. "
       r"`LonelyShift.exampleSpeeds` is the set $\{10, 48, 51, 58, 59, 92, 98, 171, 178, 195, 198, 199, 219, 224, 304\}$." + '\n\n' + CITE),
    'source': SRC, 'tags': TAGS, 'env': ENV, 'depends_on': []}],
  'theorems': [], 'solutions': []}
for short, (title, sig, args, target, nl, expl) in STMTS.items():
    name = 'LonelyShift.' + short
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_LonelyShift_{short}.lean'), 'w').write(PRE + stmt + '\n')
    sol = body + f'\ntheorem solution {sig} :=\n  {name}' + (f' {args}' if args else '') + '\n'
    open(os.path.join(S, 'Solutions', f'Sol_LonelyShift_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': PRE,
      'formal_statement': stmt, 'natural_language_statement': nl + '\n\n' + CITE, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': target})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_LonelyShift_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' The solution uses only propext, Classical.choice and Quot.sound.',
      'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
