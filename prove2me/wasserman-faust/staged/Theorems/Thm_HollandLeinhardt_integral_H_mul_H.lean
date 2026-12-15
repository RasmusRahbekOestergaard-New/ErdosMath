import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

theorem HollandLeinhardt.integral_H_mul_H [IsProbabilityMeasure μ] (u v : ι) :
    μ[H k cls u * H k cls v] =
      ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v := by sorry
