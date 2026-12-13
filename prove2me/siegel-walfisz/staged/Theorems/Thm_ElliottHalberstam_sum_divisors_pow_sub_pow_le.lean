import Mathlib

open Finset

theorem ElliottHalberstam.sum_divisors_pow_sub_pow_le {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by sorry
