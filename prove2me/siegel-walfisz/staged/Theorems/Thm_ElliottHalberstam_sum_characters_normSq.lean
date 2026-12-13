import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_characters_normSq (U : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 =
      q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := by sorry
