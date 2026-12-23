import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem ComplexAnalysisExtra.injective_entire_iff_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Injective f ↔ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a * z + b := by sorry
