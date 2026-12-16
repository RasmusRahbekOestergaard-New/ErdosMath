import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem WassermanFaust.covariance_H_of_indep (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = -((Fintype.card V).choose k * (q u * q v)) := by sorry
