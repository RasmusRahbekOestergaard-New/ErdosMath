import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cast_negCount_of_bipartition {A : Set V} [DecidablePred (· ∈ A)]
    (hA : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p : ZMod 2) = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) := by sorry
