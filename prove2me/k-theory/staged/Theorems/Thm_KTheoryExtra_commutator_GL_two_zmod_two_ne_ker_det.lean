import Mathlib

open Matrix

theorem KTheoryExtra.commutator_GL_two_zmod_two_ne_ker_det :
    commutator (GL (Fin 2) (ZMod 2)) ≠ (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* _).ker := by sorry
