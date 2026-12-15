import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.covariance_asym_null (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadAsym, H 2 (subgraphClass 2 X) dyadNull; μ] =
      -(g.choose 2 * (2 * p * (1 - p) * (1 - p) ^ 2)) := by sorry
