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

theorem ComplexAnalysisExtra.const_or_id_of_comp_self {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : DifferentiableOn ℂ f U) (hmaps : MapsTo f U U) (hidem : ∀ z ∈ U, f (f z) = f z) :
    (∃ c, ∀ z ∈ U, f z = c) ∨ ∀ z ∈ U, f z = z := by sorry
