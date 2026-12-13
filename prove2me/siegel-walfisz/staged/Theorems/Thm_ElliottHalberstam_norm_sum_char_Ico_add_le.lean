import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_char_Ico_add_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a L : ℕ) :
    ‖∑ n ∈ Ico a (a + L), χ (n : ZMod q)‖ ≤ q := by sorry
