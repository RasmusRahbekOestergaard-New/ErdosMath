import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.covariance_H [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = (Fintype.card V).choose k *
      (-(pbar μ k cls u * pbar μ k cls v) +
        ∑ j ∈ range k, ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbarj μ k cls j u v - pbar μ k cls u * pbar μ k cls v)) := by sorry
