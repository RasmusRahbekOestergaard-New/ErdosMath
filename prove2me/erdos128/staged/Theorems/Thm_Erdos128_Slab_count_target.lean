import Mathlib
import Definitions.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.count_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) :
    ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
      ((univ.filter fun i => fold G c i v = i ∨ fold G c i v = i + 2).card : ℝ) := by sorry
