import Mathlib
import Definitions.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.pow_eq_symbolicPow_iff {E : Finset (Finset (Fin n))} {t : ℕ} :
    sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t ↔
      ∀ a : Fin n → ℕ, SymbMem E t a → PowMem E t a := by sorry
