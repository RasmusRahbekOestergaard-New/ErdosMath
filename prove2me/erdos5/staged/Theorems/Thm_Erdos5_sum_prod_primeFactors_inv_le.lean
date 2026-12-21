import Mathlib

open Finset

theorem Erdos5.sum_prod_primeFactors_inv_le (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ 3 * D := by sorry
