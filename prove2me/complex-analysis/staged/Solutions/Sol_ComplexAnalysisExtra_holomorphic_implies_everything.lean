import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem solution {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U ∧ ContDiffOn ℂ ⊤ f U ∧ (∀ n, DifferentiableOn ℂ (iteratedDeriv n f) U) ∧
      ∀ c r, ball c r ⊆ U → ∀ z ∈ ball c r,
        HasSum (fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n) (f z) := by
  have han := hf.analyticOnNhd hU
  refine ⟨han, hf.contDiffOn hU, fun n => ?_, fun c r hr z hz => ?_⟩
  · rw [iteratedDeriv_eq_iterate]
    exact (han.iterated_deriv n).differentiableOn
  · have := hasSum_taylorSeries_on_ball (hf.mono hr) hz
    refine this.congr_fun fun n => ?_
    simp only [smul_eq_mul]; ring
