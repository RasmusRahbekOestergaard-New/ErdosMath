import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.mean_asym (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadAsym] = g.choose 2 * (2 * p * (1 - p)) := by sorry
