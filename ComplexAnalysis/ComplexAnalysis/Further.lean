import ComplexAnalysis.Classical
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Reverse

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

namespace ComplexAnalysisExtra

/-- **Liouville, sublinear form.** An entire function with `f(z)/z → 0` as `z → ∞` is constant. -/
theorem eq_of_tendsto_div {f : ℂ → ℂ} (hf : Differentiable ℂ f)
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

/-- An entire function omitting a closed ray `{a + t b : t ≥ 0}` (`b ≠ 0`) is constant. -/
theorem eq_of_forall_ne_add_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hb : b ≠ 0)
    (h : ∀ z, ∀ t : ℝ, 0 ≤ t → f z ≠ a + t * b) (z w : ℂ) : f z = f w := by
  set u := fun z => -(f z - a) / b with hu
  have hslit : ∀ z, u z ∈ slitPlane := by
    intro z
    rw [mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    apply h z (-(u z).re) (by linarith [hc.1])
    have hu' : u z = ((u z).re : ℂ) := by apply Complex.ext <;> simp [hc.2]
    have : f z = a - u z * b := by simp only [hu]; field_simp; ring
    rw [this, hu']; simp only [ofReal_re, ofReal_neg]; ring
  set g := fun z => u z ^ ((2 : ℕ) : ℂ)⁻¹ with hg
  have hud : Differentiable ℂ u := fun z => (((hf z).sub_const a).neg).div_const b
  have hgd : Differentiable ℂ g := fun z =>
    DifferentiableAt.cpow (hud z) (differentiableAt_const _) (hslit z)
  have hre : ∀ z, ((-1 : ℂ) * g z).re ≤ 0 := by
    intro z
    have hne : u z ≠ 0 := slitPlane_ne_zero (hslit z)
    simp only [neg_one_mul, neg_re, Left.neg_nonpos_iff, hg]
    rw [cpow_def_of_ne_zero hne, exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have := neg_pi_lt_arg (u z)
      simp only [log_im, mul_im, inv_re, inv_im, natCast_re, natCast_im]
      norm_num
      nlinarith [Real.pi_pos]
    · have := arg_le_pi (u z)
      simp only [log_im, mul_im, inv_re, inv_im, natCast_re, natCast_im]
      norm_num
      nlinarith [Real.pi_pos]
  have hgc := eq_of_re_mul_le hgd (neg_ne_zero.2 one_ne_zero) hre
  have hsq : ∀ z, g z ^ 2 = u z := fun z => cpow_nat_inv_pow _ two_ne_zero
  have huc : u z = u w := by rw [← hsq z, ← hsq w, hgc z w]
  simp only [hu, div_left_inj' hb, neg_inj, sub_left_inj] at huc
  exact huc

/-- If a holomorphic self-map `f` of a connected open set satisfies `f ∘ f = f`, then `f` is
constant or the identity. -/
theorem const_or_id_of_comp_self {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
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

/-- The entire involutions (`f ∘ f = id`) are `z ↦ z` and `z ↦ b - z`. -/
theorem entire_involutive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z, f (f z) = z) :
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

/-- A complex polynomial has `|p(z)| ≥ |leading coefficient|` at some point of the unit circle;
in particular a monic polynomial has modulus at least `1` somewhere on the unit circle. -/
theorem exists_norm_eq_one_leadingCoeff_le (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖p.leadingCoeff‖ ≤ ‖p.eval z‖ := by
  set q := p.reverse
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm (U := ball (0 : ℂ) 1)
    isBounded_ball ⟨0, mem_ball_self one_pos⟩ (q.differentiable.diffContOnCl)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hle := hmax (subset_closure (mem_ball_self one_pos))
  simp only [mem_ofPred_eq, comp_apply] at hle
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at hle
  refine ⟨z⁻¹, by rw [norm_inv, hz, inv_one], hle.trans (le_of_eq ?_)⟩
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ p
  rw [invOf_eq_inv, inv_inv] at this
  simp only [Polynomial.eval₂_id] at this
  rw [← this, norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one]

lemma hasDerivAt_mob (a x : ℂ) (h : 1 - conj a * x ≠ 0) :
    HasDerivAt (mob a) ((1 - conj a * a) / (1 - conj a * x) ^ 2) x := by
  have h' : HasDerivAt (fun y => (y - a) / (1 - conj a * y)) _ x :=
    ((hasDerivAt_id' x).sub_const a).div
      ((hasDerivAt_const x (1 : ℂ)).sub ((hasDerivAt_id' x).const_mul (conj a))) h
  convert h' using 1
  congr 1; ring

/-- **Schwarz–Pick lemma, derivative form.** A holomorphic self-map of the unit disc satisfies
`|f'(z)| (1 - |z|²) ≤ 1 - |f(z)|²`. -/
theorem norm_deriv_mul_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖f z‖ ^ 2 := by
  set w := f z with hwdef
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
  set g := fun x => mob w (f (mob (-z) x)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_mob hw).comp (hd.comp (differentiableOn_mob hz') (mob_mapsTo hz'))
      ((hf.comp (mob_mapsTo hz')))
  have hg0 : g 0 = 0 := by simp only [hg, mob_zero, neg_neg, ← hwdef, mob_self]
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun x hx => by
    rw [hg0]
    exact ball_subset_closedBall ((mob_mapsTo hw).comp (hf.comp (mob_mapsTo hz')) hx)
  have hle := norm_deriv_le_div_of_mapsTo_ball hgd hgm one_pos
  rw [div_one] at hle
  -- chain rule at 0
  have h1 : HasDerivAt (mob (-z)) (1 - ‖z‖ ^ 2 : ℂ) 0 := by
    have := hasDerivAt_mob (-z) 0 (by simp)
    convert this using 1
    rw [map_neg, mul_zero, sub_zero, one_pow, div_one, neg_mul_neg, Complex.conj_mul']
  have hfz : DifferentiableAt ℂ f z :=
    hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  have hm0 : mob (-z) 0 = z := by rw [mob_zero, neg_neg]
  have h2 : HasDerivAt f (deriv f z) (mob (-z) 0) := by rw [hm0]; exact hfz.hasDerivAt
  have hww : 1 - conj w * w ≠ 0 := one_sub_conj_mul_ne_zero hw hw
  have h3 : HasDerivAt (mob w) ((1 - conj w * w) / (1 - conj w * w) ^ 2) (f (mob (-z) 0)) := by
    rw [hm0]; exact hasDerivAt_mob w w hww
  have hch := h3.comp (0 : ℂ) (h2.comp (0 : ℂ) h1)
  rw [show (mob w ∘ f ∘ mob (-z)) = g from rfl] at hch
  rw [hch.deriv, Complex.conj_mul'] at hle
  have hw2 : (1 : ℝ) - ‖w‖ ^ 2 > 0 := by nlinarith [norm_nonneg w]
  have hz2 : (1 : ℝ) - ‖z‖ ^ 2 > 0 := by nlinarith [norm_nonneg z]
  have e : ((1 - (‖w‖ : ℂ) ^ 2) / (1 - (‖w‖ : ℂ) ^ 2) ^ 2) * (deriv f z * (1 - ‖z‖ ^ 2)) =
      ((deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := by
    have : (1 - (‖w‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast hw2.ne'
    push_cast; field_simp
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz2.le,
    Real.norm_of_nonneg hw2.le, div_le_one hw2] at hle
  exact hle

end ComplexAnalysisExtra
