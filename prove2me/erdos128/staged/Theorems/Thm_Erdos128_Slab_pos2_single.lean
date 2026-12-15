import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.pos2_single : ∀ S : Finset (Fin 5), S.card = 1 → ∀ i s,
    pos2 S i s = i ∨ pos2 S i s = i + 2 ∨ pos2 S i s = i + 1 := by sorry
