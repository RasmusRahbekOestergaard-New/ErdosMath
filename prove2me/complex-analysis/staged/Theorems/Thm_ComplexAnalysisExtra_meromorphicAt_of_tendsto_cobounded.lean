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

theorem ComplexAnalysisExtra.meromorphicAt_of_tendsto_cobounded {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hlim : Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ)) :
    MeromorphicAt f c ∧ meromorphicOrderAt f c < 0 := by sorry
