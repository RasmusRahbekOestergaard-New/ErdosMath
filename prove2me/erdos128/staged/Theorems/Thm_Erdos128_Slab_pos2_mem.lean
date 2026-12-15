import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.pos2_mem : ∀ S : Finset (Fin 5), Indep S → ∀ i s, pos2 S i s ∈ cand S := by sorry
