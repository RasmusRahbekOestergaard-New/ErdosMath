import Mathlib
import Definitions.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.mem_sqfreeIdeal_pow_iff {E : Finset (Finset (Fin n))} {t : ℕ}
    {f : MvPolynomial (Fin n) K} :
    f ∈ sqfreeIdeal K E ^ t ↔ ∀ s ∈ f.support, PowMem E t s := by sorry
