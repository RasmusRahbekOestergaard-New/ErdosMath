import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.triad_variance (u : IsoClass 3) :
    Var[H 3 (subgraphClass 3 X) u; μ] = g.choose 3 *
      (pbar μ 3 (subgraphClass 3 X) u * (1 - pbar μ 3 (subgraphClass 3 X) u) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2)) := by sorry
