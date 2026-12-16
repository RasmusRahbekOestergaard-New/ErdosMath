import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}

theorem Erdos128.Slab.exists_half_le_strong (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hF : Feasible (lfold G c σ) x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * epsStar G c x - epsStar G c x ^ 2 / 50 +
        Bbar G (lfold G c σ) x := by sorry
