import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.covariance_H_grouped [IsProbabilityMeasure μ]
    (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (u v : ι) :
    cov[H k cls u, H k cls v; μ] =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
        k.choose j : ℝ) * pbarj μ k cls j u v -
      ((Fintype.card V).choose k * pbar μ k cls u) *
        ((Fintype.card V).choose k * pbar μ k cls v) := by sorry
