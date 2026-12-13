import Mathlib

open Finset

theorem ElliottHalberstam.sum_card_divisors_le (N : ℕ) :
    ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by sorry
