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

theorem solution {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : DifferentiableOn ℂ f U) (hmaps : MapsTo f U U) (hidem : ∀ z ∈ U, f (f z) = f z) :
    (∃ c, ∀ z ∈ U, f z = c) ∨ ∀ z ∈ U, f z = z := by
  have han := hd.analyticOnNhd ho
  rcases han.is_constant_or_isOpen hc with hconst | hopen
  · exact Or.inl hconst
  right
  rcases U.eq_empty_or_nonempty with hU | ⟨z₁, hz₁⟩
  · simp [hU]
  have hz₀ : f z₁ ∈ U := hmaps hz₁
  have himg : IsOpen (f '' U) := hopen U subset_rfl ho
  have hev : f =ᶠ[𝓝 (f z₁)] id := by
    filter_upwards [himg.mem_nhds ⟨z₁, hz₁, rfl⟩] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hidem x hx
  have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hc hz₀ hev
  exact fun z hz => this hz
