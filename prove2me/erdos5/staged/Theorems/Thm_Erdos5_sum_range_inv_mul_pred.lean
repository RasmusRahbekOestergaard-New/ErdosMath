import Mathlib

open Finset

theorem Erdos5.sum_range_inv_mul_pred (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ range (k + 1), 1 / ((n : ℝ) * (n - 1)) = 1 - 1 / k := by sorry
