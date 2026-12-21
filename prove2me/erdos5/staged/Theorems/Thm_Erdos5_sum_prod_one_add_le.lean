import Mathlib

open Finset
open Classical

theorem Erdos5.sum_prod_one_add_le (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∀ t : ℕ, ∑ d ∈ Icc 1 t, ∏ p ∈ s with p ∣ d, (1 + w p) ≤
      t * ∏ p ∈ s, (1 + w p / p) := by sorry
