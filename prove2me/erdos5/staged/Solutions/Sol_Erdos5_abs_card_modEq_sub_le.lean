import Mathlib

open Finset
theorem solution (x a r : ℕ) (ha : 0 < a) :
    |((#{n ∈ range x | n ≡ r [MOD a]} : ℕ) : ℝ) - x / a| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card x ha r]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ((x / a : ℕ) : ℝ) ≤ x / a := Nat.cast_div_le
  have h2 : (x : ℝ) / a < ((x / a : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ ha']
    have := Nat.lt_div_mul_add ha (a := x)
    have h3 : (x : ℝ) < ((x / a : ℕ) : ℝ) * a + a := by exact_mod_cast this
    linarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith
