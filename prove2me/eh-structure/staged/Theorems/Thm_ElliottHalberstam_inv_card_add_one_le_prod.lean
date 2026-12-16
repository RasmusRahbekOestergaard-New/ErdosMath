import Mathlib

open Finset

theorem ElliottHalberstam.inv_card_add_one_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ((#S : ℝ) + 1)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by sorry
