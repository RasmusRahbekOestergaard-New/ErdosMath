import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.integral_H_eq [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    (u : ι) : μ[H k cls u] = (Fintype.card V).choose k * pbar μ k cls u := by sorry
