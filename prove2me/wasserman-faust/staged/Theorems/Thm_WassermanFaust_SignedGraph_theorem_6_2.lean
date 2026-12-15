import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.theorem_6_2 (hS : S.graph = ⊤) :
    List.TFAE [S.IsClusterable, ∃! r : Setoid V, S.IsClustering r,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 → S.negCount c ≠ 1] := by sorry
