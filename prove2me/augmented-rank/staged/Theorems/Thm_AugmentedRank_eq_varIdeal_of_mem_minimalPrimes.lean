import Mathlib
import Definitions.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.eq_varIdeal_of_mem_minimalPrimes {E : Finset (Finset (Fin n))}
    {p : Ideal (MvPolynomial (Fin n) K)} (hp : p ∈ (sqfreeIdeal K E).minimalPrimes) :
    ∃ C, IsCover E C ∧ p = varIdeal K C := by sorry
