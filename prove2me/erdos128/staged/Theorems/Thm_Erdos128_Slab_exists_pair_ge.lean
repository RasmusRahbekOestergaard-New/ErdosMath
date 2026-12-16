import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_pair_ge {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) :
    ∃ i, 2 / 5 ≤ mass f x i + mass f x (i + 2) := by sorry
