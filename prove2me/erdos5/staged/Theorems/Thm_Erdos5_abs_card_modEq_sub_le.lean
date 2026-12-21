import Mathlib

open Finset

theorem Erdos5.abs_card_modEq_sub_le (x a r : ℕ) (ha : 0 < a) :
    |((#{n ∈ range x | n ≡ r [MOD a]} : ℕ) : ℝ) - x / a| ≤ 1 := by sorry
