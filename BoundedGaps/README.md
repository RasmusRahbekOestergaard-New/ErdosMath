# Bounded gaps between primes in Lean, unconditionally

Not an Erdős problem, but the strongest consequence so far of our Bombieri–Vinogradov proof:

> **Theorem** (Polymath 8b, 2014). p_{n+1} − p_n ≤ 246 for infinitely many n.
>
> **Theorem** (Maynard, 2015). p_{n+1} − p_n ≤ 600 for infinitely many n.

Both are proved in Lean here with no `sorry` and no hypotheses:

```
'frequently_prime_gap_le_246' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_gap_le_246' depends on axioms: [propext, Classical.choice, Quot.sound]
'nth_prime_gap_le_246' depends on axioms: [propext, Classical.choice, Quot.sound]
'frequently_prime_gap_le_600' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## How it fits together

The proof has two halves, written by different people.

* **The sieve** is [AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib)
  (Apache 2.0, by Evan Chen, Sidharth Hariharan, Kenny Lau, Bhavik Mehta, Ken Ono, Ashvin
  Swaminathan, Jesse Thorner, Yunzhou Xie and AxiomProver). It formalises Maynard's multidimensional
  sieve, the Polymath 8b enlarged variational problem with a numerical certificate at k = 50 and an
  admissible 50-tuple of diameter 246, and Maynard's k = 105 bound of 600. There the
  Bombieri–Vinogradov theorem is a hypothesis, `BombieriVinogradov`, which is never discharged.
* **The Bombieri–Vinogradov theorem** is our `ElliottHalberstam.bombieriVinogradov`
  ([`ElliottHalberstam`](../ElliottHalberstam)), proved from scratch with the large sieve, Vaughan's
  identity, Siegel's theorem and the Siegel–Walfisz theorem.

`ElliottHalberstam/PrimeGapsBridge.lean` proves PrimeGapsLib's hypothesis, copied verbatim from its
Mathlib-only statement file, from our theorem. The two statements differ only in small ways: theirs
takes real x ≥ 3 and A ≥ 1, ours integer x > 2 and A > 0. The moduli q ≤ x^θ are covered by using
our theorem at a slightly larger level θ′ < 1/2. This project then feeds the hypothesis to
PrimeGapsLib.

| File | Contents |
|---|---|
| `BoundedGaps/Hypothesis.lean` | `bombieriVinogradov_primeGaps : BombieriVinogradov`, PrimeGapsLib's hypothesis |
| `BoundedGaps/Gap600.lean` | `frequently_prime_gap_le_600`, `nth_prime_gap_le_600`, `prime_gap_le_600` |
| `BoundedGaps/Gap246.lean` | `frequently_prime_gap_le_246`, `nth_prime_gap_le_246`, `prime_gap_le_246` |

The statements use only Mathlib's `Nat.nth Nat.Prime` and `Nat.Prime`, for example

```lean
theorem frequently_prime_gap_le_246 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246
theorem prime_gap_le_246 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246
```

## Building

PrimeGapsLib uses an older Mathlib than `ElliottHalberstam` (Lean v4.33.0-rc1 and Mathlib
`288f16d`, against v4.33.1 and `0df444a`). This project pins PrimeGapsLib's versions and
compiles the `ElliottHalberstam` sources against them, so PrimeGapsLib and its dependency
PrimeNumberTheoremAnd build unchanged. The `ElliottHalberstam` files compile under both Mathlib
versions.

```
lake exe cache get
lake build
```

On a 4-core machine with the Mathlib cache, the full build (PrimeNumberTheoremAnd, PrimeGapsLib
with its certificate, and our files) took about 10 minutes.

Note that `lake build` here writes `ElliottHalberstam`'s build files for the older Mathlib into
`../ElliottHalberstam/.lake`, so the next `lake build` inside `ElliottHalberstam` rebuilds them.

## What is next

* **EH ⇒ 12.** Under the Elliott–Halberstam conjecture, Maynard's sieve with k = 5 gives 12.
  PrimeGapsLib's main proposition is stated for levels θ < 1/2 only, so this needs that
  restriction lifted (Maynard's argument works for any level θ < 1) and a certificate for M₅ > 2.
* **Below 246.** Lowering the bound further needs equidistribution beyond Bombieri–Vinogradov,
  such as Zhang-type estimates for smooth moduli.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383–413.
* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes*, Res. Math. Sci. 1 (2014), Art. 12.
* E. Chen et al., *Lean formalization of bounded gaps between primes* (blueprint),
  https://primegaps.axiommath.ai/blueprint.pdf.
