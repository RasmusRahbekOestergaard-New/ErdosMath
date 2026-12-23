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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Reverse

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

theorem ComplexAnalysisExtra.norm_deriv_mul_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖f z‖ ^ 2 := by sorry
