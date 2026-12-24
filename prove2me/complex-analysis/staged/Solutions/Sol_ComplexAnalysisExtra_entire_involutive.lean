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
import Theorems.Thm_ComplexAnalysisExtra_injective_entire_iff_affine

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate
open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z, f (f z) = z) :
    (∀ z, f z = z) ∨ ∃ b, ∀ z, f z = -z + b := by
  have hinj : Injective f := fun x y hxy => by rw [← h x, ← h y, hxy]
  obtain ⟨a, b, ha, hab⟩ := (injective_entire_iff_affine hf).1 hinj
  have h0 := h 0
  have h1 := h 1
  rw [hab 0, hab (a * 0 + b)] at h0
  rw [hab 1, hab (a * 1 + b)] at h1
  have ha2 : a ^ 2 = 1 := by linear_combination h1 - h0
  rcases sq_eq_one_iff.1 ha2 with rfl | rfl
  · left
    have hb : b = 0 := by linear_combination h0 / 2
    intro z; rw [hab, hb]; ring
  · right; exact ⟨b, fun z => by rw [hab]; ring⟩
