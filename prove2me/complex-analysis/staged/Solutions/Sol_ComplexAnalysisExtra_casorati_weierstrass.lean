import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem solution {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (hc : ¬ MeromorphicAt f c) :
    ∀ U ∈ 𝓝 c, Dense (f '' (U \ {c})) := by
  intro U hU
  by_contra hd
  rw [dense_iff_inter_open] at hd
  push Not at hd
  obtain ⟨V, hVo, ⟨w, hwV⟩, hV⟩ := hd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo w hwV
  have h1 : ∀ᶠ z in 𝓝 c, z ∈ U ∧ (z ≠ c → DifferentiableAt ℂ f z) :=
    (show ∀ᶠ z in 𝓝 c, z ∈ U from hU).and (eventually_nhdsWithin_iff.1 hf)
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1 h1
  have hfar : ∀ z ∈ ball c r \ {c}, ε ≤ ‖f z - w‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hzU : z ∈ U \ {c} := ⟨(hrU hz.1).1, hz.2⟩
    have : f z ∈ V ∩ f '' (U \ {c}) := ⟨hball (by rwa [mem_ball, dist_eq_norm]), z, hzU, rfl⟩
    rw [hV] at this
    exact this
  set h : ℂ → ℂ := fun z => (f z - w)⁻¹ with hh
  have hdiff : DifferentiableOn ℂ h (ball c r \ {c}) := by
    intro z hz
    have hne : f z - w ≠ 0 := by
      intro h0; have := hfar z hz; rw [h0, norm_zero] at this; linarith
    exact ((((hrU hz.1).2 hz.2).sub_const w).inv hne).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ h '' (ball c r \ {c})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [comp_apply, hh, norm_inv]
    exact inv_anti₀ hε (hfar z hz)
  have hH := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr) hdiff hbdd
  set H := update h c ((𝓝[≠] c).limUnder h)
  have hHan : AnalyticAt ℂ H c := hH.analyticAt (ball_mem_nhds c hr)
  apply hc
  have hm : MeromorphicAt (fun z => w + (H z)⁻¹) c :=
    (MeromorphicAt.const w c).add hHan.meromorphicAt.inv
  refine hm.congr ?_
  have : ∀ᶠ z in 𝓝[≠] c, z ∈ ball c r \ {c} :=
    sdiff_mem_nhdsWithin_compl (ball_mem_nhds c hr) {c}
  filter_upwards [this] with z hz
  have hzc : z ≠ c := hz.2
  simp only [H, update_of_ne hzc, hh, inv_inv]
  ring
