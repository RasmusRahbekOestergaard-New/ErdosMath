import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.isBalanced_iff_forall_closedWalk :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), S.IsPositive c := by sorry
