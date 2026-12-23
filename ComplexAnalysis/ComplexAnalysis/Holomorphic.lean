import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

namespace ComplexAnalysisExtra

/-- **Casorati–Weierstrass.** If `f` is holomorphic on a punctured neighbourhood of `c` and is
not meromorphic at `c` (so `c` is an essential singularity), then `f` maps every punctured
neighbourhood of `c` onto a dense subset of `ℂ`. -/
theorem casorati_weierstrass {f : ℂ → ℂ} {c : ℂ}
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

/-- **Liouville's theorem with polynomial growth.** An entire function with
`‖f z‖ ≤ C (1 + ‖z‖) ^ n` is a polynomial of degree at most `n`. -/
theorem exists_polynomial_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {n : ℕ}
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0); simpa using this
  have hvan : ∀ k, n < k → iteratedDeriv k f 0 = 0 := by
    intro k hk
    rw [← norm_le_zero_iff]
    set K : ℝ := k.factorial * C * 2 ^ n
    refine ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hest := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := C * (2 * R) ^ n)
      k hR0 hf.diffContOnCl (fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        refine (hb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC)
        rw [hz]; linarith)
    refine hest.trans ?_
    rw [div_le_div_iff₀ (by positivity) hR0, mul_pow]
    have hkn : R ^ (n + 1) ≤ R ^ k := pow_le_pow_right₀ hR (by omega)
    have : (k.factorial : ℝ) * (C * (2 ^ n * R ^ n)) * R = K * R ^ (n + 1) := by
      simp only [K]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hkn (by positivity)
  refine ⟨∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * Polynomial.X ^ k, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hk; omega)
  · intro z
    rw [← taylorSeries_eq_of_entire' 0 z hf, tsum_eq_sum (s := Finset.range (n + 1))]
    · simp [Polynomial.eval_finsetSum]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hvan k (by omega)]

/-- A non-constant entire function has dense image. -/
theorem dense_range_of_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z w, f z ≠ f w) :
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

/-- A polynomial whose evaluation map `ℂ → ℂ` is injective has degree one. -/
theorem polynomial_eval_injective {p : Polynomial ℂ} (hp : Injective p.eval) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, p.eval z = a * z + b := by
  classical
  set q := p - Polynomial.C (p.eval 0) with hq
  have hqeval : ∀ z, q.eval z = p.eval z - p.eval 0 := by simp [hq]
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 1) h
    rw [hqeval, Polynomial.eval_zero, sub_eq_zero] at this
    exact one_ne_zero (hp this)
  have hroots : q.roots = Multiset.replicate q.natDegree 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => ?_⟩
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot, hqeval, sub_eq_zero] at hb
    exact hp hb
  set m := q.natDegree
  have hqform : ∀ z, q.eval z = q.leadingCoeff * z ^ m := by
    intro z
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q)), hroots]
    simp
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
  have hpform : ∀ z, p.eval z = q.leadingCoeff * z ^ m + p.eval 0 := by
    intro z; have := hqform z; rw [hqeval] at this; linear_combination this
  have hm0 : m ≠ 0 := by
    intro h
    have := hp (show p.eval 0 = p.eval 1 by rw [hpform 0, hpform 1, h]; simp)
    exact zero_ne_one this
  have hm1 : m = 1 := by
    by_contra h
    have hprim := Complex.isPrimitiveRoot_exp m hm0
    have hne := hprim.ne_one (by omega)
    apply hne
    apply hp
    show p.eval _ = p.eval _
    rw [hpform (cexp _), hpform 1, hprim.pow_eq_one, one_pow]
  exact ⟨q.leadingCoeff, p.eval 0, hlc, fun z => by rw [hpform, hm1, pow_one]⟩

/-- **Injective entire functions are affine.** -/
theorem injective_entire_iff_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Injective f ↔ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a * z + b := by
  constructor
  swap
  · rintro ⟨a, b, ha, hab⟩ z w h
    rw [hab, hab] at h
    exact mul_left_cancel₀ ha (add_right_cancel h)
  intro hinj
  -- `f` is an open map
  have hopen : IsOpenMap f := by
    rcases (hf.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with ⟨w, hw⟩ | h
    · exact absurd (hinj ((hw 0).trans (hw 1).symm)) zero_ne_one
    · exact h
  set g : ℂ → ℂ := fun w => f w⁻¹ with hg
  have hgd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hf _).comp w (differentiableAt_inv hw)
  have hmero : MeromorphicAt g 0 := by
    by_contra hnm
    have hdense := casorati_weierstrass hgd hnm (ball 0 1) (ball_mem_nhds 0 one_pos)
    obtain ⟨_, ⟨z, hz, rfl⟩, w, ⟨hw, hw0⟩, hwz⟩ :=
      hdense.inter_open_nonempty _ (hopen _ isOpen_ball) ⟨f 0, 0, mem_ball_self one_pos, rfl⟩
    have := hinj hwz
    simp only [mem_ball, dist_zero_right] at hz hw
    have hw0' : w ≠ 0 := hw0
    have : ‖w⁻¹‖ < 1 := this ▸ hz
    rw [norm_inv] at this
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0'
    rw [inv_lt_one₀ hwpos] at this
    linarith
  obtain ⟨n, hn⟩ := hmero
  -- bound near infinity
  obtain ⟨r, hr, hM⟩ : ∃ r > 0, ∀ w : ℂ, ‖w‖ < r → ‖(w - 0) ^ n • g w‖ ≤ ‖(0 - 0 : ℂ) ^ n • g 0‖ + 1 := by
    have := hn.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r, hr, fun w hw => (h (by simpa using hw)).le⟩
  set M := ‖(0 - 0 : ℂ) ^ n • g 0‖ + 1
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r⁻¹).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
  have hbound : ∀ z, ‖f z‖ ≤ (B + M) * (1 + ‖z‖) ^ n := by
    intro z
    have h1 : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg z])
    by_cases hz : ‖z‖ ≤ r⁻¹
    · have := hB z (by simpa using hz)
      nlinarith
    · push Not at hz
      have hzpos : 0 < ‖z‖ := lt_trans (by positivity) hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
      have hw : ‖z⁻¹‖ < r := by
        rw [norm_inv]; exact (inv_lt_comm₀ hr hzpos).1 hz
      have := hM z⁻¹ hw
      simp only [sub_zero, smul_eq_mul, hg, inv_inv, norm_mul, norm_pow, norm_inv] at this
      have hzn : 0 < ‖z‖ ^ n := pow_pos hzpos n
      have hfz : ‖f z‖ ≤ M * ‖z‖ ^ n := by
        rw [inv_pow, inv_mul_le_iff₀ hzn] at this; linarith
      have : ‖z‖ ^ n ≤ (1 + ‖z‖) ^ n := pow_le_pow_left₀ hzpos.le (by linarith) n
      nlinarith
  obtain ⟨p, -, hp⟩ := exists_polynomial_of_norm_le hf hbound
  have hpinj : Injective p.eval := fun z w h => hinj (by rw [hp, hp]; exact h)
  obtain ⟨a, b, ha, hab⟩ := polynomial_eval_injective hpinj
  exact ⟨a, b, ha, fun z => by rw [hp, hab]⟩

/-- **Injective holomorphic functions have nonvanishing derivative.** If `f` is holomorphic and
injective on an open set `U`, then `f' ≠ 0` at every point of `U`. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {c : ℂ} (hc : c ∈ U) : deriv f c ≠ 0 := by
  intro hd
  have hUn : U ∈ 𝓝 c := hU.mem_nhds hc
  have han : AnalyticAt ℂ f c := hf.analyticAt hUn
  have hUe : ∀ᶠ z in 𝓝 c, z ∈ U := hUn
  have hnz : ¬ ∀ᶠ z in 𝓝 c, f z - f c = 0 := by
    intro h
    have : ∀ᶠ z in 𝓝[≠] c, z ∈ U ∧ f z - f c = 0 := nhdsWithin_le_nhds (hUe.and h)
    obtain ⟨z, ⟨hzU, hz⟩, hzc⟩ := (this.and self_mem_nhdsWithin).exists
    exact hzc (hinj hzU hc (sub_eq_zero.1 hz))
  obtain ⟨m, g, hg, hgc, hfg⟩ :=
    ((han.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff).2 hnz
  simp only [smul_eq_mul, Pi.sub_apply] at hfg
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hgc
    have := hfg.self_of_nhds
    simpa using this.symm
  have hm1 : m ≠ 1 := by
    rintro rfl
    apply hgc
    have hF : HasDerivAt (fun z => f c + (z - c) * g z) (1 * g c + (c - c) * deriv g c) c :=
      (((hasDerivAt_id c).sub_const c).mul hg.differentiableAt.hasDerivAt).const_add (f c)
    have heq : f =ᶠ[𝓝 c] fun z => f c + (z - c) * g z := by
      filter_upwards [hfg] with z hz
      rw [pow_one] at hz
      linear_combination hz
    rw [← hd, (hF.congr_of_eventuallyEq heq).deriv]
    simp
  -- an `m`-th root of `g / g c` near `c`
  set h : ℂ → ℂ := fun z => (g z / g c) ^ ((m : ℂ)⁻¹) with hh
  have hhan : AnalyticAt ℂ h c :=
    (hg.div analyticAt_const hgc).cpow analyticAt_const (by simp [hgc, one_mem_slitPlane])
  set φ : ℂ → ℂ := fun z => (z - c) * h z with hφ
  have hφan : AnalyticAt ℂ φ c := (analyticAt_id.sub analyticAt_const).mul hhan
  have hφc : φ c = 0 := by simp [hφ]
  have hid : ∀ᶠ z in 𝓝 c, f z - f c = g c * φ z ^ m := by
    filter_upwards [hfg] with z hz
    rw [hz, hφ, mul_pow, hh]
    simp only
    rw [cpow_nat_inv_pow _ hm0]
    field_simp
  rcases hφan.eventually_constant_or_nhds_le_map_nhds with hconst | hmap
  · apply hnz
    filter_upwards [hid, hconst] with z hz hz'
    rw [hz, hz', hφc, zero_pow hm0, mul_zero]
  set S := {z | z ∈ U ∧ f z - f c = g c * φ z ^ m}
  have hS : S ∈ 𝓝 c := hUe.and hid
  have hφS : φ '' S ∈ 𝓝 (0 : ℂ) := hφc ▸ hmap (image_mem_map hS)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hφS
  have hprim := Complex.isPrimitiveRoot_exp m hm0
  set ζ := cexp (2 * ↑Real.pi * I / ↑m)
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0
  set a : ℂ := ((δ / 2 : ℝ) : ℂ)
  have ha0 : a ≠ 0 := by simp [a]; linarith
  have hanorm : ‖a‖ < δ := by
    simp only [a, norm_real, Real.norm_eq_abs]; rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨z₁, ⟨hz₁U, hz₁⟩, hφ₁⟩ := hball (show a ∈ ball 0 δ by simpa using hanorm)
  obtain ⟨z₂, ⟨hz₂U, hz₂⟩, hφ₂⟩ := hball (show ζ * a ∈ ball 0 δ by simpa [hζn] using hanorm)
  have : z₁ = z₂ := hinj hz₁U hz₂U (by
    have h1 := hz₁; have h2 := hz₂
    rw [hφ₁] at h1; rw [hφ₂, mul_pow, hprim.pow_eq_one, one_mul] at h2
    linear_combination h1 - h2)
  apply hζ1
  have : ζ * a = 1 * a := by rw [← hφ₂, ← this, hφ₁, one_mul]
  exact mul_right_cancel₀ ha0 this

/-- **Holomorphic implies (almost) everything.** A function that is complex differentiable on an
open set `U` is analytic there, infinitely differentiable, all its derivatives are holomorphic,
and on every disc inside `U` it is the sum of its Taylor series. (These facts are in Mathlib;
this theorem collects them in one statement.) -/
theorem holomorphic_implies_everything {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U ∧ ContDiffOn ℂ ⊤ f U ∧ (∀ n, DifferentiableOn ℂ (iteratedDeriv n f) U) ∧
      ∀ c r, ball c r ⊆ U → ∀ z ∈ ball c r,
        HasSum (fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n) (f z) := by
  have han := hf.analyticOnNhd hU
  refine ⟨han, hf.contDiffOn hU, fun n => ?_, fun c r hr z hz => ?_⟩
  · rw [iteratedDeriv_eq_iterate]
    exact (han.iterated_deriv n).differentiableOn
  · have := hasSum_taylorSeries_on_ball (hf.mono hr) hz
    refine this.congr_fun fun n => ?_
    simp only [smul_eq_mul]; ring

end ComplexAnalysisExtra
