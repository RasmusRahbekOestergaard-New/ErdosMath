import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.cast_negCount_bypass (hS : S.IsBalanced) [DecidableEq V] {u v : V}
    (p : S.graph.Walk u v) : (S.negCount p.bypass : ZMod 2) = S.negCount p := by sorry
