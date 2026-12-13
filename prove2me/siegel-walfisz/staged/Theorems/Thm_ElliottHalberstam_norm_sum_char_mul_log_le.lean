import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_char_mul_log_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (Y : ℕ) :
    ‖∑ m ∈ Ico 1 (Y + 1), χ (m : ZMod q) * (Real.log m : ℂ)‖ ≤ q * Real.log Y := by sorry
