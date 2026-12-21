import Mathlib

open Finset

theorem Erdos5.sum_prod_primeFactors_one_add_le (w : ℕ → ℝ) (c : ℝ) (hw : ∀ n, 0 ≤ w n)
    (hwc : ∀ n : ℕ, w n / n ≤ c * (1 / ((n : ℝ) * (n - 1)))) (hc : 0 ≤ c) (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 + w p) ≤ Real.exp c * D := by sorry
