import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order
import Theorems.Thm_ComplexAnalysisExtra_meromorphicAt_of_tendsto_cobounded
import Theorems.Thm_ComplexAnalysisExtra_exists_polynomial_of_meromorphicAt_inv

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate
open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hlim : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  refine exists_polynomial_of_meromorphicAt_inv hf ?_
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w => f w⁻¹) w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hf _).comp w (differentiableAt_inv hw)
  exact (meromorphicAt_of_tendsto_cobounded hd
    (hlim.comp tendsto_inv₀_nhdsNE_zero)).1
