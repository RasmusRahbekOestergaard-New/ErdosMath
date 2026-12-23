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

theorem ComplexAnalysisExtra.eqOn_of_isMinOn_norm {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsPreconnected U)
    (ho : IsOpen U) (hd : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) (hc : c ∈ U)
    (hm : IsMinOn (norm ∘ f) U c) : EqOn f (const ℂ (f c)) U := by sorry
