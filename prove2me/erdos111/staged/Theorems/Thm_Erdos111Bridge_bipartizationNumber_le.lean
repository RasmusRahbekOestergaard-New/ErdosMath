import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.bipartizationNumber_le (H : G.Subgraph) (hfin : H.verts.Finite) :
    bipartizationNumber H ≤ bipartiteDistance (G.induce H.verts) := by sorry
