import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.parseval_zmod (Φ : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * Φ j‖ ^ 2 =
      q * ∑ j : ZMod q, ‖Φ j‖ ^ 2 := by sorry
