import Mathlib
import Definitions.Def_AR_Rounding

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.exists_even_subfamily {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E)
    (T : Finset ι) (hT : augRank E < T.card) :
    ∃ S ⊆ T, S.Nonempty ∧ Even S.card ∧ ∀ i, Even (∑ j ∈ S, ind (f j) i) := by sorry
