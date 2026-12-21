import Mathlib

open Finset

theorem Erdos5.sum_sq_prod_primeFactors_inv_le (D : ℕ) :
    ∑ d ∈ Icc 1 D, (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ 729 * D := by sorry
