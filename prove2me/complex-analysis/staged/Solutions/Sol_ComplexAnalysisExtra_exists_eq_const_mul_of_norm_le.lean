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

theorem solution {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hle : ∀ z, ‖f z‖ ≤ ‖g z‖) : ∃ c : ℂ, ∀ z, f z = c * g z := by
  classical
  have hgan : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  by_cases hzero : ∃ z₀, ∀ᶠ z in 𝓝 z₀, g z = 0
  · obtain ⟨z₀, hz₀⟩ := hzero
    have := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀) hz₀
    refine ⟨0, fun z => ?_⟩
    have hgz : g z = 0 := this (mem_univ z)
    have := hle z
    rw [hgz, norm_zero] at this
    simpa using norm_le_zero_iff.1 this
  push Not at hzero
  have hiso : ∀ z, ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := fun z =>
    ((hgan z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero).resolve_left (Filter.not_eventually.2 (hzero z))
  set q : ℂ → ℂ := fun z => f z / g z
  set H : ℂ → ℂ := fun z => if g z = 0 then (𝓝[≠] z).limUnder q else q z
  have hq1 : ∀ z, g z ≠ 0 → ‖q z‖ ≤ 1 := fun z hz => by
    simp only [q, norm_div]
    exact div_le_one_of_le₀ (hle z) (norm_nonneg _)
  have hHd : Differentiable ℂ H := by
    intro z₀
    by_cases hz₀ : g z₀ = 0
    · obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ≠ z₀ → g w ≠ 0 := by
        obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hiso z₀))
        exact ⟨r, hr, fun w hw hne => h hw hne⟩
      have hqd : DifferentiableOn ℂ q (ball z₀ r \ {z₀}) := fun w hw =>
        ((hf w).div (hg w) (hball w hw.1 hw.2)).differentiableWithinAt
      have hqb : BddAbove (norm ∘ q '' (ball z₀ r \ {z₀})) :=
        ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hq1 w (hball w hw.1 hw.2)⟩
      have hU := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds z₀ hr) hqd hqb
      have heq : H =ᶠ[𝓝 z₀] update q z₀ ((𝓝[≠] z₀).limUnder q) := by
        filter_upwards [ball_mem_nhds z₀ hr] with w hw
        by_cases hwz : w = z₀
        · subst hwz; simp [H, hz₀]
        · simp [H, update_of_ne hwz, hball w hw hwz]
      exact ((hU.differentiableAt (ball_mem_nhds z₀ hr))).congr_of_eventuallyEq heq
    · have heq : H =ᶠ[𝓝 z₀] q := by
        filter_upwards [(hg z₀).continuousAt.eventually_ne hz₀] with w hw
        simp [H, hw]
      exact ((hf z₀).div (hg z₀) hz₀).congr_of_eventuallyEq heq
  have hH1 : ∀ z, ‖H z‖ ≤ 1 := by
    intro z
    by_cases hz : g z = 0
    · have hlim : Tendsto H (𝓝[≠] z) (𝓝 (H z)) :=
        (hHd z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim.norm ?_
      filter_upwards [hiso z] with w hw
      simpa [H, hw] using hq1 w hw
    · simpa [H, hz] using hq1 z hz
  have hHb : Bornology.IsBounded (range H) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, by rintro _ ⟨z, rfl⟩; simpa using hH1 z⟩
  refine ⟨H 0, fun z => ?_⟩
  rw [hHd.apply_eq_apply_of_bounded hHb 0 z]
  by_cases hz : g z = 0
  · have := hle z
    rw [hz, norm_zero] at this
    rw [hz, mul_zero]; exact norm_le_zero_iff.1 this
  · simp [H, hz, q, div_mul_cancel₀ _ hz]
