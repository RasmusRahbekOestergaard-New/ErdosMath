import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_half_fold {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (i₀ : Fin 5) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 20 * (mass f x i₀ + mass f x (i₀ + 2) - 2 / 5)) +
        badIn G f univ x := by sorry
