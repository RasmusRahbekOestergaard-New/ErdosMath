import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.dyad_mean (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * pbar μ 2 (subgraphClass 2 X) u := by sorry
