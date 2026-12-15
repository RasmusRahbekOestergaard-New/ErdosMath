import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.triad_covariance {u v : IsoClass 3} (huv : u ≠ v) :
    cov[H 3 (subgraphClass 3 X) u, H 3 (subgraphClass 3 X) v; μ] = g.choose 3 *
      (-(pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v)) := by sorry
