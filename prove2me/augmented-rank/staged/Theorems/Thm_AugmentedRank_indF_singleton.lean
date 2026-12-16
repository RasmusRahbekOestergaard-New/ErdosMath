import Mathlib
import Definitions.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.indF_singleton (i : Fin n) : indF {i} = Finsupp.single i 1 := by sorry
