import Mathlib

theorem KTheoryExtra.exists_not_isSquare_and_not_isSquare_one_sub {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ u : F, ¬IsSquare u ∧ ¬IsSquare (1 - u) := by sorry
