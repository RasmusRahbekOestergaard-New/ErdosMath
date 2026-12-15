import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.isBalanced_iff_triangles (hS : S.graph = ⊤) :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 →
      S.IsPositive c := by sorry
