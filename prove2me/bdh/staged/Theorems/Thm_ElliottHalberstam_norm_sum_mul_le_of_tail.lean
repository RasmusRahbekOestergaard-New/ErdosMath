import Mathlib

open Finset
variable {q : ℕ} [NeZero q]
omit [NeZero q] in

theorem ElliottHalberstam.norm_sum_mul_le_of_tail (c : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (hB : ∀ k, ‖∑ n ∈ Ico k N, c n‖ ≤ B) :
    ∀ (L a : ℕ) (f : ℕ → ℝ), Monotone f → 0 ≤ f a → a + L + 1 = N →
      ‖∑ n ∈ Ico a N, c n * (f n : ℂ)‖ ≤ B * f (N - 1) := by sorry
