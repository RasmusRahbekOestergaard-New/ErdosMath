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

theorem ComplexAnalysisExtra.norm_deriv_le_two_mul_re {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).re) : ‖deriv f 0‖ ≤ 2 * (f 0).re := by sorry
