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

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

theorem ComplexAnalysisExtra.exists_polynomial_of_meromorphicAt_inv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmero : MeromorphicAt (fun w => f w⁻¹) 0) : ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by sorry
