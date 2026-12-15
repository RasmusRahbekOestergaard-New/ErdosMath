import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.half_target {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (i : Fin 5) (b : Bool)
    (ht0 : 0 ≤ 1 / 2 - pairW f x i) (ht3 : 1 / 2 - pairW f x i ≤ mass f x (i + 3))
    (ht4 : 1 / 2 - pairW f x i ≤ mass f x (i + 4)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (1 / 2 - pairW f x i) * (if b then mass f x (i + 2) else mass f x i) +
        badIn G f (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x := by sorry
