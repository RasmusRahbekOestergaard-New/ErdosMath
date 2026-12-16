import Mathlib
import Definitions.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.pow_eq_symbolicPow_of_le_card (E : Finset (Finset (Fin n)))
    (h : ∀ t, 1 ≤ t → t ≤ (E.card + 1) / 2 →
      sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t)
    (t : ℕ) : sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t := by sorry
