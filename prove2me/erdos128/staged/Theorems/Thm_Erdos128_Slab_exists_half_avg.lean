import Mathlib
import Definitions.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_half_avg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x := by sorry
