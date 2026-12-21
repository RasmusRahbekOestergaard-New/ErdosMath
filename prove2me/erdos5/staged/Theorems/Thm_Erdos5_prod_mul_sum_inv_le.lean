import Mathlib

open Finset
open Classical

theorem Erdos5.prod_mul_sum_inv_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ V : ℕ, (∏ p ∈ s, (1 - 1 / (p : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ) ≤
      ∑ b ∈ Icc 1 V with ∀ p ∈ s, ¬ p ∣ b, 1 / (b : ℝ) := by sorry
