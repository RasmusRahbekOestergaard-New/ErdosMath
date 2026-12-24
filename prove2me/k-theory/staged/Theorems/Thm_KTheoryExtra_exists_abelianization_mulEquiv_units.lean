import Mathlib

open Matrix

theorem KTheoryExtra.exists_abelianization_mulEquiv_units {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Type*} [Field F]
    (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    ∃ e : Abelianization (GL ι F) ≃* Fˣ,
      ∀ g : GL ι F, e (Abelianization.of g) = GeneralLinearGroup.det g := by sorry
