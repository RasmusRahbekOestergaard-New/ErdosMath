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

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : Tendsto (fun z => f z / z) (Bornology.cobounded ℂ) (𝓝 0)) (z w : ℂ) : f z = f w := by
  set g := dslope f 0
  have hg : Differentiable ℂ g := fun x =>
    ((differentiableOn_dslope univ_mem).2 hf.differentiableOn).differentiableAt (univ_mem' fun _ => trivial)
  have h0 : Tendsto (fun z : ℂ => f 0 / z) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div] using (tendsto_const_nhds (x := ‖f 0‖)).div_atTop tendsto_norm_cobounded_atTop
  have hlim : Tendsto g (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have := h.sub h0
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_gt_atTop 0)] with x hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    simp [g, dslope_of_ne _ hx0, slope_def_field, sub_div]
  have hz : ∀ x, x ≠ 0 → f x = f 0 := fun x hx => by
    have := hg.apply_eq_of_tendsto_cocompact x hlim
    simp only [g, dslope_of_ne _ hx, slope_def_field, sub_zero, div_eq_zero_iff, hx, or_false,
      sub_eq_zero] at this
    exact this
  have hz' : ∀ x, f x = f 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx]
    · exact hz x hx
  rw [hz' z, hz' w]
