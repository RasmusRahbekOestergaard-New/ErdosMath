import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.prob_dyad (hX : IsBernoulli μ X p) {a b : Fin g} (hab : a ≠ b)
    (u : IsoClass 2) :
    μ.real {ω | dyadOf (X ω a b) (X ω b a) = u} = dyadProb p u := by sorry
