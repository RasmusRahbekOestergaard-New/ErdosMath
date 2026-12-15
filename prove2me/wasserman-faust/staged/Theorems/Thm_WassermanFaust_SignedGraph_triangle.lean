import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}

theorem WassermanFaust.SignedGraph.triangle {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hS : S.graph = ⊤) :
    ∃ c : S.graph.Walk u u, c.IsCycle ∧ c.length = 3 ∧
      (S.negCount c : ZMod 2) = S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) ∧
      S.negCount c = (if S.negative s(u, v) then 1 else 0) +
        (if S.negative s(v, w) then 1 else 0) + (if S.negative s(w, u) then 1 else 0) := by sorry
