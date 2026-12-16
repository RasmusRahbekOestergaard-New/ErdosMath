import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.pullback_gen {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ mass f x j) (hzs : ∑ j, z j = 1 / 2)
    (used : Finset (Fin 5)) (hused : ∀ j, z j ≠ 0 → j ∈ used) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + badIn G f used x := by sorry
