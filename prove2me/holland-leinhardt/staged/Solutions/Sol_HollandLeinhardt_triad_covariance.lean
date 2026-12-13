import Mathlib
import Definitions.Def_HL_Census
import Theorems.Thm_HollandLeinhardt_covariance_H
import Theorems.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution {u v : IsoClass 3} (huv : u ≠ v) :
    cov[H 3 (subgraphClass 3 X) u, H 3 (subgraphClass 3 X) v; μ] = g.choose 3 *
      (-(pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v)) := by
  rw [covariance_H μ 3 _ (measurableSet_subgraphClass hX) huv]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring
