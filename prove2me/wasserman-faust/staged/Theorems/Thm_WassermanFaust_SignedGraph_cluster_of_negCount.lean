import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cluster_of_negCount {r : Setoid V}
    (hr : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p = 0 → r u v) ∧ (S.negCount p = 1 → ¬ r u v) := by sorry
