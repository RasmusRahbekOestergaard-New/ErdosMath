import Mathlib
import Definitions.Def_HL_Census
import Theorems.Thm_HollandLeinhardt_variance_H
import Theorems.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution (u : IsoClass 2) :
    Var[H 2 (subgraphClass 2 X) u; μ] = g.choose 2 *
      (pbar μ 2 (subgraphClass 2 X) u * (1 - pbar μ 2 (subgraphClass 2 X) u) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2)) := by
  rw [variance_H μ 2 _ (measurableSet_subgraphClass hX)]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 2 1 = 2 from rfl]
  push_cast
  ring
