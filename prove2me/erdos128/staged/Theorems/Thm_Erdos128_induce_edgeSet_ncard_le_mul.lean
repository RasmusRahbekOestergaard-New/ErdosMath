import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.induce_edgeSet_ncard_le_mul {V : Type*} {G : SimpleGraph V} {S T Y : Set V}
    (hT : T.Finite) (hY : Y.Finite)
    (h : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → p ∈ T ∧ q ∈ Y ∨ p ∈ Y ∧ q ∈ T) :
    (G.induce S).edgeSet.ncard ≤ T.ncard * Y.ncard := by sorry
