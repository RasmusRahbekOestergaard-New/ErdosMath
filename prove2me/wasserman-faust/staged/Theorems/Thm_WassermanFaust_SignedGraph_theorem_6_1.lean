import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.theorem_6_1 [Finite V] :
    S.IsClusterableFin ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by sorry
