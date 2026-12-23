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

theorem solution {f : ℂ → ℂ} {U : Set ℂ} (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hd : DiffContOnCl ℂ f U) (h0 : ∀ z ∈ closure U, f z ≠ 0) :
    ∃ z ∈ frontier U, IsMinOn (norm ∘ f) (closure U) z := by
  have hinv : DiffContOnCl ℂ (fun z => (f z)⁻¹) U :=
    ⟨fun z hz => (hd.differentiableOn z hz).inv (h0 z (subset_closure hz)),
      hd.continuousOn.inv₀ h0⟩
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hinv
  refine ⟨z, hz, fun w hw => ?_⟩
  have hzc : z ∈ closure U := frontier_subset_closure hz
  have := hmax hw
  simp only [mem_ofPred_eq, comp_apply, norm_inv] at this ⊢
  exact (inv_le_inv₀ (norm_pos_iff.2 (h0 w hw)) (norm_pos_iff.2 (h0 z hzc))).1 this
