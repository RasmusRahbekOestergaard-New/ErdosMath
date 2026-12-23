import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z w, f z ≠ f w) :
    Dense (range f) := by
  by_contra hd
  rw [dense_iff_inter_open] at hd
  push Not at hd
  obtain ⟨V, hVo, ⟨w, hwV⟩, hV⟩ := hd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo w hwV
  have hfar : ∀ z, ε ≤ ‖f z - w‖ := by
    intro z
    by_contra hlt
    push Not at hlt
    have : f z ∈ V ∩ range f := ⟨hball (by rwa [mem_ball, dist_eq_norm]), z, rfl⟩
    rw [hV] at this
    exact this
  have hne : ∀ z, f z - w ≠ 0 := fun z h0 => by
    have := hfar z; rw [h0, norm_zero] at this; linarith
  have hg : Differentiable ℂ (fun z => (f z - w)⁻¹) := fun z => ((hf z).sub_const w).inv (hne z)
  have hgb : Bornology.IsBounded (range fun z => (f z - w)⁻¹) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ hε (hfar z)
  obtain ⟨z, w', hzw⟩ := hnc
  apply hzw
  have := hg.apply_eq_apply_of_bounded hgb z w'
  have := congrArg (·⁻¹) this
  simp only [inv_inv] at this
  linear_combination this
