# Erdős Problem 488 is false: a Lean formalisation

Erdős Problem 488 ([erdosproblems.com/488](https://www.erdosproblems.com/488)): let A be a finite set
of positive integers, B the positive integers divisible by some element of A, and b(x) = |B ∩ [1, x]|.
Is it true that b(m)/m < 2·b(n)/n for all m > n ≥ max(A)?

**No.** `Erdos488.not_statement` proves the negation of `erdos_488`, copied verbatim from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/488.lean`), as `Erdos488.Statement`.

```
'Erdos488.not_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`. The mathematics follows `note.md`, the counterexample
note: A is the set of 61-smooth integers in (T, 67T − 1], n = 67T − 1, and m is a suitable large
multiple. As in the note, this is an existence proof. No explicit T is computed, and the first
working T is expected to be astronomically large.

## Build

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

(The default Mathlib cache host may be blocked in some environments; `cache.mathlib.org` mirrors it.)

## Files

| File | Contents |
|---|---|
| `Erdos488/Smooth.lean` | 61-smooth numbers; Ψ(x) = #smooth in [1, x]; Ψ(2^L) ≤ (L+1)^18 and Ψ(67^j) ≥ j+1; arbitrarily large j with Ψ(67^(j+1)) ≤ 1.01·Ψ(67^j) |
| `Erdos488/Counting.lean` | W = ∏_{p ≤ 61}(1 − 1/p) = 770527199232000/5855632691117327; φ(P) = P·W; Step 1 (b(n) = \|A\|); Step 2 (a smooth u > T has a divisor in (T, 61T]); exact lower bound b(m) ≥ m·W·Σ_{u∈U} 1/u |
| `Erdos488/Analytic.lean` | Step 4: some T, Z with 2\|A_T\| ≤ W(67T − 1)·Σ_{smooth T<u≤Z} 1/u |
| `Erdos488/Main.lean` | the statement and `not_statement` |

## How the formal proof differs from the note

The argument is the note's, rearranged to avoid analysis that is heavy in Lean:

* **No natural density or Euler product.** Step 3 needs only a *lower* bound on b(m)/m. Fix a
  finite set U of smooth numbers above T and let m = (n+1)·P·∏_{u∈U} u, where P = ∏_{p ≤ 61} p.
  The sets {u·j : 1 ≤ j ≤ m/u, gcd(j, P) = 1} for u ∈ U are pairwise disjoint subsets of B, each
  with exactly (m/(uP))·φ(P) elements. This gives b(m)/m ≥ W·Σ_{u∈U} 1/u without any infinite sum.
* **No integrals.** Step 4 averages over integers T ∈ [66000, Y) with weight 1/T instead of over
  real τ with dτ/τ. The block sum Σ_{u/67 < T < u} 1/T is bounded by log 68 < 4.25, by telescoping
  1/T ≤ log T − log(T − 1).
* **No limit Ψ(67x)/Ψ(x) → 1.** It is enough to have arbitrarily large Y = 67^j with
  Ψ(67Y) ≤ 1.01·Ψ(Y). If this failed from some point on, Ψ(67^j) would grow like 1.01^j. But a
  smooth number up to 2^L is determined by its 18 exponents, each at most L, so
  Ψ(2^L) ≤ (L+1)^18.

The numerical heart is 0.99·(67 − 1/66000)·W ≥ 8.72 > 8.585 = 2·4.25·1.01 (the note's
67W > 2 ln 67, with a little room spent on discretisation).

## Status and credit

The problem's page listed it as open on 24 November 2026. A preprint by Zongmin Liu
(<https://zenodo.org/records/23439872>, October 2026) states that counterexamples exist; see
`note.md` for the relation. The Lean proof is checked by Lean and Mathlib only; no human expert
has reviewed it.
