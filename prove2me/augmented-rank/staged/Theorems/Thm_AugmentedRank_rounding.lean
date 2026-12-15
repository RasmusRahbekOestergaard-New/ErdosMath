import Mathlib
import Definitions.Def_AR_Rounding

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.rounding (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a)
    {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E) (T : Finset ι) :
    PowMem E ((T.card + 1) / 2) (half (∑ j ∈ T, ind (f j))) := by sorry
