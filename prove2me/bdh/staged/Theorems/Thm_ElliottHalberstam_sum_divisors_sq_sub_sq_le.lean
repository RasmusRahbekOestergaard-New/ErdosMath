import Mathlib

open Finset

theorem ElliottHalberstam.sum_divisors_sq_sub_sq_le (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤
      (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by sorry
