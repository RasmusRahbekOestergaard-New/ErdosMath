# Prime gaps of at most 162: a conditional reduction in Lean

**This is not a proof that prime gaps are at most 162 infinitely often.** It is a Lean proof of the
elementary steps of the argument, with the whole analytic part as one named hypothesis that
nothing here proves.

```lean
theorem prime_gap_le_162_of_oneHitPositivity (hpos : OneHitPositivity tuple162) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 162

theorem frequently_nth_prime_gap_le_162_of_oneHitPositivity (hpos : OneHitPositivity tuple162) :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 162
```

## What is proved (no `sorry`, standard axioms only)

| File | Contents |
|---|---|
| `BoundedGaps162/Tuple.lean` | `tuple162`, a set of 36 shifts in [0, 162]; `tuple162_admissible`: it misses a residue class modulo every prime |
| `BoundedGaps162/OneHit.lean` | `exists_two_le_primeCount_of_oneHit`: the one-hit criterion. If D ≥ 0 and D ≥ H pointwise, w ≥ 0 and Σ w(n)(r(n)H(n) − D(n)) > 0, where r(n) counts the primes among n + h, then some n has r(n) ≥ 2 |
| `BoundedGaps162/Ledger.lean` | The final real arithmetic of the numerical ledger: `mask_loss_le`, `prime_side_ge`, `multiplier_gain_ge`, `ledger_total`. Hypotheses restate the outputs of the Python certificates; the quantities are not defined in Lean, so this checks the last additions and square roots only |
| `BoundedGaps162/Gaps.lean` | From one-hit positivity to two primes at distance ≤ 162 beyond every bound, and from there to consecutive primes (`Nat.nth Nat.Prime`) |

`Audit.lean` prints the axioms: `propext`, `Classical.choice`, `Quot.sound` for every theorem.

## What is assumed

```lean
def OneHitPositivity (H : Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ (s : Finset ℕ) (w D Hf : ℕ → ℝ),
    (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, 0 ≤ D n) ∧ (∀ n ∈ s, Hf n ≤ D n) ∧
      0 < ∑ n ∈ s, w n * ((primeCount H n : ℝ) * Hf n - D n)
```

For `tuple162` this hypothesis carries all of the analytic number theory. It is essentially as
strong as the conclusion: it holds as soon as some n beyond N has two primes among n + h. The
Lean statement therefore says only that the one-hit criterion and the passage to consecutive
primes are sound; it gives no evidence that the hypothesis is true.

The evidence for the hypothesis is outside Lean, in
[`BoundedGapsResearch`](../BoundedGapsResearch) (README §8): Glazer's sieve construction for the
bound 158, run with 36 positions and without the rows that use the hybrid large sieve derived from
Young's theorem, gives a positive numerical ledger with certified bounds, **if** that manuscript's
distribution estimates hold with 36 positions. Those estimates are unrefereed and we have not
verified them. `ledger_total_pos` checks only the final addition of that ledger; the quantities in
it are not defined in Lean.

Admissibility of the tuple is proved but not used by the conditional theorems; it is the
necessary condition for the hypothesis to be possible at all. The exhaustive search in
`BoundedGapsResearch` shows that 162 is the least diameter of an admissible 36-tuple.

## Building

Lean v4.33.1 and Mathlib `0df444a`, as in `ElliottHalberstam`.

```
lake exe cache get && lake build && lake env lean Audit.lean
```
