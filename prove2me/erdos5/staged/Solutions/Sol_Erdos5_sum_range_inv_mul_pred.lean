import Mathlib

open Finset
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ range (k + 1), 1 / ((n : ℝ) * (n - 1)) = 1 - 1 / k := by
  induction k, hk using Nat.le_induction with
  | base => simp [sum_range_succ]
  | succ k hk ih =>
    rw [sum_range_succ, ih]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 - 1 = k by ring]
    field_simp
    ring
