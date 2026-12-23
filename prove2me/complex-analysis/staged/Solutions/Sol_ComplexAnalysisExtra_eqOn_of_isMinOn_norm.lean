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

theorem solution {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsPreconnected U)
    (ho : IsOpen U) (hd : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) (hc : c ∈ U)
    (hm : IsMinOn (norm ∘ f) U c) : EqOn f (const ℂ (f c)) U := by
  have hinv : DifferentiableOn ℂ (fun z => (f z)⁻¹) U := fun z hz =>
    ((hd z hz).inv (h0 z hz))
  have hmax : IsMaxOn (norm ∘ fun z => (f z)⁻¹) U c := fun z hz => by
    simp only [mem_ofPred_eq, comp_apply, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (h0 c hc)) (hm hz)
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU ho hinv hc hmax
  intro z hz
  have := this hz
  simp only [const_apply] at this ⊢
  exact inv_injective this
