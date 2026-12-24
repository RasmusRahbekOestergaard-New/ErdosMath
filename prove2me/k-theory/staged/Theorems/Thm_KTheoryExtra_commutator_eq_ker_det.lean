import Mathlib

open Matrix

theorem KTheoryExtra.commutator_eq_ker_det {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    commutator (GL ι F) = (GeneralLinearGroup.det : GL ι F →* Fˣ).ker := by sorry
