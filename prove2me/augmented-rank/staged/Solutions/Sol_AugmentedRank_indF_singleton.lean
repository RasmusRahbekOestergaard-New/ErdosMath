import Mathlib
import Definitions.Def_AR_Ideal

section
open Finset MvPolynomial Pointwise

namespace AugmentedRank

variable {n : ℕ} {K : Type*} [Field K]

@[simp] lemma coe_indF (e : Finset (Fin n)) : ⇑(indF e) = ind e := by simp [indF]

end AugmentedRank
end

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]
theorem solution (i : Fin n) : indF {i} = Finsupp.single i 1 := by
  ext j; simp [ind, Finsupp.single_apply, eq_comm]
