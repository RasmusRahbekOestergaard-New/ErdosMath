import Mathlib
import Definitions.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.exists_good_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ i, (2 + eps G c x) / 5 ≤
      merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) := by sorry
