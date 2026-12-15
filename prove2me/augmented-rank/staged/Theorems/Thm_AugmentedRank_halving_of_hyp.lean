import Mathlib
import Definitions.Def_AR_Rounding

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.halving_of_hyp (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a) :
    Halving E := by sorry
