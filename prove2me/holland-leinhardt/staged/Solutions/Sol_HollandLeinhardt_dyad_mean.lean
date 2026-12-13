import Mathlib
import Definitions.Def_HL_Census
import Theorems.Thm_HollandLeinhardt_integral_H_eq
import Theorems.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * pbar μ 2 (subgraphClass 2 X) u := by
  simpa using integral_H_eq μ 2 (subgraphClass 2 X) (measurableSet_subgraphClass hX) u
