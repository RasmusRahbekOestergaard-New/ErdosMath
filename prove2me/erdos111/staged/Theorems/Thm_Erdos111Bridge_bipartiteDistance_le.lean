import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.bipartiteDistance_le (S : Set V) (hS : S.Finite) :
    bipartiteDistance (G.induce S) ≤ bipartizationNumber ((⊤ : G.Subgraph).induce S) := by sorry
