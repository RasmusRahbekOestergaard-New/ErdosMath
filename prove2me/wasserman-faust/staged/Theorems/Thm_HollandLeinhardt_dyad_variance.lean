import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.dyad_variance (u : IsoClass 2) :
    Var[H 2 (subgraphClass 2 X) u; μ] = g.choose 2 *
      (pbar μ 2 (subgraphClass 2 X) u * (1 - pbar μ 2 (subgraphClass 2 X) u) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2)) := by sorry
