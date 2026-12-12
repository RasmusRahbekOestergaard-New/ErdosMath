# Erdős Problem 528: the connective constant of self-avoiding walks

Erdős Problem 528 ([erdosproblems.com/528](https://www.erdosproblems.com/528)): let f(n, k) count
the self-avoiding walks of n steps from the origin in ℤᵏ. Determine
C_k = lim_{n → ∞} f(n, k)^{1/n}.

**Status: open.** No closed form is known or expected. What is known: the limit exists
(Hammersley and Morton 1954), k ≤ C_k ≤ 2k − 1 is trivial, Kesten (1963) showed
C_k = 2k − 1 − 1/(2k) + O(1/k²), and on the square lattice 2.62 ≤ C₂ ≤ 2.696 (Conway and Guttmann
1993; Alm 1993), with C₂ = 2.63815853… computed numerically (Jacobsen, Scullard and Guttmann 2016).
The site lists no formalised statement.

This folder gives a Lean formalisation of the problem and of the classical facts, with no `sorry`,
and turns two of the theorems into a way to get rigorous numerical bounds from exact counts.
It does not determine C_k, and the numerical bounds here are weaker than the published ones.

## What is proved in Lean

| Theorem | Statement |
|---|---|
| `Erdos528.f_submul` | f(m + n, k) ≤ f(m, k) · f(n, k) |
| `Erdos528.tendsto_connectiveConstant` | for k ≥ 1 the limit C_k = lim f(n, k)^{1/n} exists (Hammersley–Morton, via Fekete's lemma) |
| `Erdos528.connectiveConstant_le_root` | C_k ≤ f(n, k)^{1/n} for every n ≥ 1 |
| `Erdos528.pow_le_f`, `Erdos528.f_succ_le` | kⁿ ≤ f(n, k) and f(n + 1, k) ≤ 2k(2k − 1)ⁿ |
| `Erdos528.le_connectiveConstant`, `Erdos528.connectiveConstant_le` | k ≤ C_k ≤ 2k − 1 |
| `Erdos528.b_supermul` | bridges are supermultiplicative: b(m) · b(n) ≤ b(m + n) |
| `Erdos528.root_b_le_connectiveConstant` | b(n)^{1/n} ≤ C_k for every n ≥ 1 (Hammersley–Welsh) |
| `Erdos528.erdos_528_known` | the limit exists and k ≤ C_k ≤ 2k − 1, in one statement |

```
'Erdos528.erdos_528_known' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos528.connectiveConstant_le_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos528.root_b_le_connectiveConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`, and the project needs only Mathlib.

**Encoding.** A walk of n steps is a sequence `w : Fin n → Fin k × Bool` of unit steps (a
coordinate and a sign). Its position after j steps is `pos w j`, the sum of the first j step
vectors, and it is self-avoiding when `pos w` is injective on {0, …, n}. A bridge in direction i
is a self-avoiding walk whose i-th coordinate after j ≥ 1 steps is strictly above the start and at
most the end. `f n k` is the number of self-avoiding walks, and `connectiveConstant k` is the limit
of `f n k ^ (1/n)`.

## Rigorous bounds on C₂ from exact counts (computer check)

By the two theorems above, b_n^{1/n} ≤ C₂ ≤ c_n^{1/n} for every n, where c_n = f(n, 2) and b_n
counts bridges. `computation/saw.c` counts both exactly up to n = 24 by depth-first search
(about 90 seconds), and `computation/check_small.py` re-counts n ≤ 10 by brute force straight from
the Lean definitions. The c_n agree with OEIS A001411.

| n | c_n | b_n | lower bound | upper bound |
|---|---|---|---|---|
| 10 | 44100 | 4029 | 2.293610 | 2.913694 |
| 20 | 897697164 | 49763899 | 2.425748 | 2.803216 |
| 24 | 46146397316 | 2235423511 | 2.452204 | 2.781885 |

So 2.4522 ≤ C₂ ≤ 2.7819, with the full table in `computation/bounds.md`. These methods converge
slowly; the published bounds 2.62 and 2.696 use much stronger techniques (Kesten's
irreducible-bridge method and Alm's transfer matrices).

## Build

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

To redo the counts: `gcc -O3 -o computation/saw computation/saw.c && computation/saw 24`.

## Files

| File | Contents |
|---|---|
| `Erdos528/Basic.lean` | definitions, submultiplicativity, the limit, trivial bounds, bridge lower bound |
| `computation/saw.c` | exact counts of walks and bridges on ℤ² |
| `computation/counts_2d.txt` | output for n ≤ 24 (n, c_n, b_n) |
| `computation/check_small.py` | independent brute-force check for n ≤ 10 |
| `computation/bounds.py`, `computation/bounds.md` | the rigorous bounds from each count |

## Possible next steps

- Alm's transfer-matrix upper bound or Kesten's irreducible-bridge lower bound, which would reach
  the published range with the same kind of counts.
- Strict bounds k < C_k < 2k − 1 for k ≥ 2 in Lean.
- Contribute the statement to google-deepmind/formal-conjectures.
