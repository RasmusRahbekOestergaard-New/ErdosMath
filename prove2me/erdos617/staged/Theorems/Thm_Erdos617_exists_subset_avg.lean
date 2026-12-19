import Mathlib
import Definitions.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.exists_subset_avg (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      P G S * (W.card * (W.card - 1)) ≤ P G W * (q * (q - 1)) := by sorry
