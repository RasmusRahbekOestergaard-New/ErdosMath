import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.P2_eq (hX : IsBernoulli μ X p) {K L : Finset (Fin g)}
    (hK : K ∈ subsets (Fin g) 2) (hL : L ∈ subsets (Fin g) 2) (hKL : K ≠ L) (u v : IsoClass 2) :
    P2 μ (subgraphClass 2 X) K L u v = dyadProb p u * dyadProb p v := by sorry
