import Mathlib

/-!
# The one-hit criterion

Let `r n` be the number of primes among `n + h`, `h ∈ H`. If `D ≥ 0` and `D ≥ Hf` pointwise on a
finite set `s`, the weight `w` is non-negative on `s`, and `∑ n ∈ s, w n * (r n * Hf n - D n) > 0`,
then some `n ∈ s` has `r n ≥ 2`. This is the criterion of Glazer's manuscript (Proposition 1.2
there); it is elementary.
-/

namespace BoundedGaps162

open Finset

/-- The number of primes among `n + h`, `h ∈ H`. -/
def primeCount (H : Finset ℕ) (n : ℕ) : ℕ := (H.filter fun h => (n + h).Prime).card

/-- **The one-hit criterion.** -/
theorem exists_two_le_primeCount_of_oneHit (H s : Finset ℕ) (w D Hf : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hD : ∀ n ∈ s, 0 ≤ D n) (hDH : ∀ n ∈ s, Hf n ≤ D n)
    (hpos : 0 < ∑ n ∈ s, w n * ((primeCount H n : ℝ) * Hf n - D n)) :
    ∃ n ∈ s, 2 ≤ primeCount H n := by
  by_contra hcon
  push Not at hcon
  have hle : ∑ n ∈ s, w n * ((primeCount H n : ℝ) * Hf n - D n) ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    apply mul_nonpos_of_nonneg_of_nonpos (hw n hn)
    have hr : primeCount H n < 2 := hcon n hn
    have hD' := hD n hn
    have hDH' := hDH n hn
    interval_cases hk : primeCount H n
    · simp; exact hD'
    · simp; exact hDH'
  exact absurd hpos (not_lt.mpr hle)

end BoundedGaps162
