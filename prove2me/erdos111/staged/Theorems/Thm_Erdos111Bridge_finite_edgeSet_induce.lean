import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.finite_edgeSet_induce (S : Set V) (hS : S.Finite) :
    ((⊤ : G.Subgraph).induce S).edgeSet.Finite := by sorry
