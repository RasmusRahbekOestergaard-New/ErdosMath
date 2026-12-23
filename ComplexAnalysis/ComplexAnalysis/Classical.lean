import ComplexAnalysis.Holomorphic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

namespace ComplexAnalysisExtra

/-- The disc automorphism `z ↦ (z - a) / (1 - conj a * z)`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have : conj a * z = 1 := by linear_combination -h
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  rw [this, norm_one] at h1
  exact lt_irrefl _ h1

lemma normSq_one_sub_sub (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have hne := one_sub_conj_mul_ne_zero ha hz
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h1 : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have h2 : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have key := normSq_one_sub_sub a z
  have : normSq (z - a) < normSq (1 - conj a * z) := by nlinarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

lemma mob_mapsTo {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢; exact norm_mob_lt ha hz

lemma mob_self (a : ℂ) : mob a a = 0 := by simp [mob]

lemma mob_zero (a : ℂ) : mob a 0 = -a := by simp [mob]

lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have hne := one_sub_conj_mul_ne_zero ha hz
  have haa : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha
  set w := mob a z with hw
  have hw' : w * (1 - conj a * z) = z - a := by rw [hw, mob, div_mul_cancel₀ _ hne]
  have hden : 1 + conj a * w ≠ 0 := by
    intro h; apply haa
    linear_combination (1 - conj a * z) * h - conj a * hw'
  simp only [mob, map_neg]
  rw [div_eq_iff (by rwa [neg_mul, sub_neg_eq_add])]
  linear_combination hw'

lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) :=
  fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ((differentiableAt_id.sub_const a).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul differentiableAt_id)) (one_sub_conj_mul_ne_zero ha hz)).differentiableWithinAt

/-- **Schwarz–Pick lemma.** A holomorphic self-map of the unit disc does not increase the
pseudo-hyperbolic distance `|(z - w) / (1 - w̄ z)|`. -/
theorem schwarz_pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖(f z - f w) / (1 - conj (f w) * f z)‖ ≤ ‖(z - w) / (1 - conj w * z)‖ := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  set g := fun u => mob (f w) (f (mob (-w) u))
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_mob hfw).comp (hd.comp (differentiableOn_mob hw') (mob_mapsTo hw'))
      ((hf.comp (mob_mapsTo hw')))
  have hgm : MapsTo g (ball 0 1) (closedBall 0 1) := fun u hu =>
    ball_subset_closedBall (mob_mapsTo hfw (hf (mob_mapsTo hw' hu)))
  have hg0 : g 0 = 0 := by simp [g, mob_zero, mob_self]
  have hu : ‖mob w z‖ < 1 := norm_mob_lt hw hz
  have := norm_le_norm_of_mapsTo_ball hgd hgm hg0 hu
  simp only [g, mob_neg_mob hw hz] at this
  simpa [mob] using this

/-- A holomorphic self-map of the unit disc with two distinct fixed points is the identity. -/
theorem eqOn_id_of_two_fixed_points {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b)
    (hfa : f a = a) (hfb : f b = b) : EqOn f id (ball 0 1) := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  set g := fun u => mob a (f (mob (-a) u)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_mob ha).comp (hd.comp (differentiableOn_mob ha') (mob_mapsTo ha'))
      ((hf.comp (mob_mapsTo ha')))
  have hg0 : g 0 = 0 := by simp [g, mob_zero, hfa, mob_self]
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun u hu => by
    rw [hg0]; exact ball_subset_closedBall (mob_mapsTo ha (hf (mob_mapsTo ha' hu)))
  set u₀ := mob a b
  have hu₀ : ‖u₀‖ < 1 := norm_mob_lt ha hb
  have hu₀0 : u₀ ≠ 0 := by
    intro h
    have := mob_neg_mob ha hb
    rw [show mob a b = u₀ from rfl, h, mob_zero, neg_neg] at this
    exact hab this
  have hgu₀ : g u₀ = u₀ := by simp only [g, u₀, mob_neg_mob ha hb, hfb]
  set h := dslope g 0
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (differentiableOn_dslope hball).2 hgd
  have hh1 : ∀ u ∈ ball (0 : ℂ) 1, ‖h u‖ ≤ 1 := fun u hu => by
    simpa using norm_dslope_le_div_of_mapsTo_ball hgd hgm hu
  have hslope : ∀ u, u ≠ 0 → h u = g u / u := fun u hu => by
    simp [h, dslope_of_ne _ hu, slope_def_field, hg0]
  have hhu₀ : h u₀ = 1 := by rw [hslope u₀ hu₀0, hgu₀, div_self hu₀0]
  have hmax : IsMaxOn (norm ∘ h) (ball 0 1) u₀ := fun u hu => by
    simp only [mem_ofPred_eq, comp_apply, hhu₀, norm_one]; exact hh1 u hu
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
    isOpen_ball hhd (mem_ball_zero_iff.2 hu₀) hmax
  have hgid : ∀ u ∈ ball (0 : ℂ) 1, g u = u := fun u hu => by
    by_cases hu0 : u = 0
    · rw [hu0, hg0]
    · have := hconst hu
      rw [hslope u hu0, const_apply, hhu₀, div_eq_one_iff_eq hu0] at this
      exact this
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hf hz)
  have := hgid (mob a z) (mem_ball_zero_iff.2 (norm_mob_lt ha hz'))
  simp only [g, mob_neg_mob ha hz'] at this
  have := congrArg (mob (-a)) this
  rwa [mob_neg_mob ha hfz, mob_neg_mob ha hz'] at this

/-- **Carathéodory's inequality.** If `f` is holomorphic on the unit disc with positive real
part, then `|f'(0)| ≤ 2 Re f(0)`. -/
theorem norm_deriv_le_two_mul_re {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).re) : ‖deriv f 0‖ ≤ 2 * (f 0).re := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set a := f 0
  have hapos : 0 < a.re := hre 0 h0
  have hden : ∀ z ∈ ball (0 : ℂ) 1, f z + conj a ≠ 0 := fun z hz h => by
    have := congrArg re h
    simp only [add_re, conj_re, zero_re] at this
    linarith [hre z hz]
  set g := fun z => (f z - a) / (f z + conj a) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    ((hd z hz).sub_const a).div ((hd z hz).add_const _) (hden z hz)
  have hg0 : g 0 = 0 := by simp [g, a]
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun z hz => by
    rw [hg0, mem_closedBall_zero_iff, hg, norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    have key : normSq (f z + conj a) - normSq (f z - a) = 4 * (f z).re * a.re := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, conj_re, conj_im]; ring
    have : normSq (f z - a) ≤ normSq (f z + conj a) := by
      nlinarith [hre z hz]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this
  have hder := norm_deriv_le_div_of_mapsTo_ball hgd hgm one_pos
  have hfd : DifferentiableAt ℂ f 0 := hd.differentiableAt (ball_mem_nhds 0 one_pos)
  have hga : HasDerivAt g ((deriv f 0 * (a + conj a) - (a - a) * deriv f 0) / (a + conj a) ^ 2) 0 :=
    (hfd.hasDerivAt.sub_const a).div (hfd.hasDerivAt.add_const _) (hden 0 h0)
  have hsum : a + conj a = (2 * a.re : ℝ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hga.deriv, sub_self, zero_mul, sub_zero, pow_two, ← div_div, mul_div_assoc,
    div_self (by rw [hsum]; exact_mod_cast (by positivity : (2 * a.re) ≠ 0)), mul_one, hsum,
    norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by positivity),
    one_div, inv_mul_eq_div, div_one] at hder
  linarith

/-- **Minimum modulus principle.** A zero-free holomorphic function on a connected open set whose
modulus attains a minimum there is constant. -/
theorem eqOn_of_isMinOn_norm {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsPreconnected U)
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

/-- **Minimum modulus principle**, boundary form. A function holomorphic on a bounded open set,
continuous and zero-free on its closure, attains the minimum of its modulus on the boundary. -/
theorem exists_mem_frontier_isMinOn_norm {f : ℂ → ℂ} {U : Set ℂ} (hb : Bornology.IsBounded U)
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

/-- An entire function whose values lie in a closed half-plane `Re (a w) ≤ b` (`a ≠ 0`)
is constant. -/
theorem eq_of_re_mul_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : a ≠ 0) {b : ℝ}
    (hle : ∀ z, (a * f z).re ≤ b) (z w : ℂ) : f z = f w := by
  have he : Differentiable ℂ (fun z => cexp (a * f z)) := fun z => ((hf z).const_mul a).cexp
  have hb : Bornology.IsBounded (range fun z => cexp (a * f z)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.exp b, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, norm_exp]
    exact Real.exp_le_exp.2 (hle z)
  have hc := he.apply_eq_apply_of_bounded hb
  have hderiv : ∀ x, deriv f x = 0 := by
    intro x
    have h1 : deriv (fun z => cexp (a * f z)) x = 0 := by
      have : (fun z => cexp (a * f z)) = fun _ => cexp (a * f x) := funext fun y => hc y x
      rw [this, deriv_const]
    have h2 := (((hf x).hasDerivAt.const_mul a).cexp).deriv
    rw [h1] at h2
    have := h2.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h ha
      · exact h
  exact is_const_of_deriv_eq_zero hf hderiv z w

/-- An entire function whose real part is bounded above is constant. -/
theorem eq_of_re_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b : ℝ} (hle : ∀ z, (f z).re ≤ b)
    (z w : ℂ) : f z = f w :=
  eq_of_re_mul_le hf one_ne_zero (b := b) (by simpa using hle) z w

/-- An entire function that is meromorphic at `∞` (i.e. `w ↦ f (1 / w)` is meromorphic at `0`)
is a polynomial. -/
theorem exists_polynomial_of_meromorphicAt_inv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmero : MeromorphicAt (fun w => f w⁻¹) 0) : ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  obtain ⟨n, hn⟩ := hmero
  obtain ⟨r, hr, hM⟩ : ∃ r > 0, ∀ w : ℂ, ‖w‖ < r →
      ‖(w - 0) ^ n • f w⁻¹‖ ≤ ‖(0 - 0 : ℂ) ^ n • f (0 : ℂ)⁻¹‖ + 1 := by
    have := hn.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r, hr, fun w hw => (h (by simpa using hw)).le⟩
  set M := ‖(0 - 0 : ℂ) ^ n • f (0 : ℂ)⁻¹‖ + 1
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
      have hw : ‖z⁻¹‖ < r := by
        rw [norm_inv]; exact (inv_lt_comm₀ hr hzpos).1 hz
      have := hM z⁻¹ hw
      simp only [sub_zero, smul_eq_mul, inv_inv, norm_mul, norm_pow, norm_inv] at this
      have hzn : 0 < ‖z‖ ^ n := pow_pos hzpos n
      have hfz : ‖f z‖ ≤ M * ‖z‖ ^ n := by
        rw [inv_pow, inv_mul_le_iff₀ hzn] at this; linarith
      have : ‖z‖ ^ n ≤ (1 + ‖z‖) ^ n := pow_le_pow_left₀ hzpos.le (by linarith) n
      nlinarith
  obtain ⟨p, -, hp⟩ := exists_polynomial_of_norm_le hf hbound
  exact ⟨p, hp⟩

/-- An isolated singularity at which `|f| → ∞` is a pole: `f` is meromorphic there, with negative
order. -/
theorem meromorphicAt_of_tendsto_cobounded {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hlim : Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ)) :
    MeromorphicAt f c ∧ meromorphicOrderAt f c < 0 := by
  have hmero : MeromorphicAt f c := by
    by_contra hnm
    have hbig : ∀ᶠ z in 𝓝[≠] c, 1 < ‖f z‖ :=
      (tendsto_norm_cobounded_atTop.comp hlim).eventually (eventually_gt_atTop 1)
    obtain ⟨U, hUo, hcU, hUc⟩ := mem_nhdsWithin.1 hbig
    have hd := casorati_weierstrass hf hnm U (hUo.mem_nhds hcU)
    obtain ⟨_, hz1, z, hz, rfl⟩ := hd.inter_open_nonempty (ball 0 1) isOpen_ball
      ⟨0, mem_ball_self one_pos⟩
    have : 1 < ‖f z‖ := hUc ⟨hz.1, hz.2⟩
    rw [mem_ball_zero_iff] at hz1
    linarith
  exact ⟨hmero, (tendsto_cobounded_iff_meromorphicOrderAt_neg hmero).1 hlim⟩

/-- An entire function with `|f(z)| → ∞` as `|z| → ∞` is a polynomial. -/
theorem exists_polynomial_of_tendsto_cobounded {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hlim : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  refine exists_polynomial_of_meromorphicAt_inv hf ?_
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w => f w⁻¹) w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hf _).comp w (differentiableAt_inv hw)
  exact (meromorphicAt_of_tendsto_cobounded hd
    (hlim.comp tendsto_inv₀_nhdsNE_zero)).1

/-- Every entire function has an entire primitive. -/
lemma exists_hasDerivAt_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, ∀ z, HasDerivAt F (f z) z :=
  ⟨fun w => Complex.wedgeIntegral 0 w f, fun z =>
    Complex.IsConservativeOn.hasDerivAt_wedgeIntegral (r := ‖z‖ + 1) hf.continuous.continuousOn
      (by rw [mem_ball_zero_iff]; linarith) hf.differentiableOn.isConservativeOn⟩

/-- A zero-free entire function has an entire logarithm. -/
lemma exists_eq_exp_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z, f z = cexp (L z) := by
  have hf' : Differentiable ℂ (deriv f) := fun z =>
    ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv z (mem_univ z)).differentiableAt
  obtain ⟨F, hF⟩ := exists_hasDerivAt_of_differentiable (f := fun z => deriv f z / f z)
    (fun z => (hf' z).div (hf z) (h0 z))
  have hFd : Differentiable ℂ F := fun z => (hF z).differentiableAt
  set k := fun z => f z * cexp (-F z)
  have hk : ∀ z, HasDerivAt k 0 z := by
    intro z
    have := (hf z).hasDerivAt.mul ((hF z).neg.cexp)
    have h' : f z * (deriv f z / f z) = deriv f z := mul_div_cancel₀ _ (h0 z)
    have e : deriv f z * cexp ((-F) z) + f z * (cexp ((-F) z) * -(deriv f z / f z)) = 0 := by
      linear_combination (-cexp ((-F) z)) * h'
    rw [e] at this
    exact this
  have hkc : ∀ z, k z = k 0 := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hk z).differentiableAt) (fun z => (hk z).deriv) z 0
  have hk0 : k 0 ≠ 0 := mul_ne_zero (h0 0) (Complex.exp_ne_zero _)
  refine ⟨fun z => F z + Complex.log (k 0), hFd.add_const _, fun z => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hk0, ← hkc z]
  simp only [k]
  rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- If entire functions satisfy `f² + g² = 1`, then `f = cos h` and `g = sin h` for an entire `h`. -/
theorem exists_cos_sin_of_sq_add_sq {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h1 : ∀ z, f z ^ 2 + g z ^ 2 = 1) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, f z = Complex.cos (h z) ∧ g z = Complex.sin (h z) := by
  have hprod : ∀ z, (f z + I * g z) * (f z - I * g z) = 1 := fun z => by
    rw [← h1 z]; ring_nf; rw [I_sq]; ring
  have hne : ∀ z, f z + I * g z ≠ 0 := fun z h => by
    have := hprod z; rw [h, zero_mul] at this; exact zero_ne_one this
  obtain ⟨L, hL, hLe⟩ := exists_eq_exp_of_ne_zero (hf.add (hg.const_mul I)) hne
  refine ⟨fun z => -I * L z, hL.const_mul _, fun z => ?_⟩
  have he : cexp (L z) = f z + I * g z := (hLe z).symm
  have he' : cexp (-L z) = f z - I * g z := by
    rw [Complex.exp_neg, he]
    exact (eq_inv_of_mul_eq_one_right (hprod z)).symm
  have hI1 : -I * L z * I = L z := by ring_nf; rw [I_sq]; ring
  have hI2 : -(-I * L z) * I = -L z := by ring_nf; rw [I_sq]; ring
  constructor
  · rw [Complex.cos, hI1, hI2, he, he']; ring
  · rw [Complex.sin, hI1, hI2, he, he']; ring_nf; rw [I_sq]; ring

/-- If `f` and `g` are entire and `|f| ≤ |g|` everywhere, then `f = c g` for a constant `c`. -/
theorem exists_eq_const_mul_of_norm_le {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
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

end ComplexAnalysisExtra
