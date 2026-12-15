import Mathlib
import Definitions.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.exists_half_le (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (x : V → ℝ)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 100 * eps G c x) + B G c x := by sorry
