import ComplexAnalysis.Schottky

open Complex Metric Set Filter Topology
open scoped Real

namespace ComplexAnalysisExtra

/-- **Little Picard theorem.** An entire function that omits two distinct values is constant. -/
theorem little_picard {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) (z w : ℂ) : f z = f w := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set g : ℂ → ℂ := fun z => (f z - a) / (b - a) with hgdef
  have hg : Differentiable ℂ g := fun z => ((hf z).sub_const a).div_const _
  have hg0 : ∀ z, g z ≠ 0 := fun z h => ha z <| by
    simpa [hgdef, hba, sub_eq_zero] using h
  have hg1 : ∀ z, g z ≠ 1 := fun z h => hb z <| by
    rw [hgdef, div_eq_one_iff_eq hba, sub_left_inj] at h; exact h
  obtain ⟨C, -, hC⟩ := MilnorDynamics.schottky_bound (1 / 2) (by norm_num) (by norm_num) ‖g 0‖
    (norm_nonneg _)
  have hbd : ∀ w, ‖g w‖ ≤ C := by
    intro w
    set R : ℝ := 2 * ‖w‖ + 1 with hRdef
    have hR : 0 < R := by positivity
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have key := hC (fun u => g (R * u))
      (fun u _ => ((hg _).comp u ((differentiableAt_id).const_mul _)).differentiableWithinAt)
      (fun u _ => by simp [hg0, hg1]) (by simp) (w / R) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
        linarith [norm_nonneg w])
    simpa [mul_div_cancel₀ _ hR'] using key
  have hconst := hg.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨w, rfl⟩; exact hbd w⟩) z w
  simpa [hgdef, div_left_inj' hba] using hconst

/-- If `e^f + e^g = 1` for entire `f, g`, then `f` and `g` are constant
(a corollary of the little Picard theorem: `e^f` omits `0` and `1`). -/
theorem exp_add_exp_eq_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, cexp (f z) + cexp (g z) = 1) (z w : ℂ) : f z = f w ∧ g z = g w := by
  have const_of {k : ℂ → ℂ} (hk : Differentiable ℂ k) (hk1 : ∀ z, cexp (k z) ≠ 1) :
      ∀ z w, k z = k w := by
    have hE : Differentiable ℂ (fun z => cexp (k z)) := fun z => (hk z).cexp
    have hEc := little_picard hE zero_ne_one (fun z => exp_ne_zero _) hk1
    refine is_const_of_deriv_eq_zero hk fun x => ?_
    have h1 : deriv (fun z => cexp (k z)) x = cexp (k x) * deriv k x :=
      ((hk x).hasDerivAt.cexp).deriv
    have h2 : (fun z => cexp (k z)) = fun _ => cexp (k 0) := funext fun z => hEc z 0
    rw [h2, deriv_const] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (exp_ne_zero _)
  have hf1 : ∀ z, cexp (f z) ≠ 1 := fun z h1 => exp_ne_zero (g z) (by linear_combination h z - h1)
  have hg1 : ∀ z, cexp (g z) ≠ 1 := fun z h1 => exp_ne_zero (f z) (by linear_combination h z - h1)
  exact ⟨const_of hf hf1 z w, const_of hg hg1 z w⟩

/-- Schottky's bound transported to a circle: if `f` omits `0` and `1` on the punctured disc
`0 < |z - c| < ρ` and `|f| ≤ 1` at the point `c + e^t` with `t + 2π ≤ log ρ`, then `|f| ≤ C` on the
whole circle `|z - c| = e^t`. (Apply Schottky to `u ↦ f(c + exp(t + R u))`, `R = log ρ - t`.) -/
lemma norm_le_on_sphere_of_omits {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (ball c ρ \ {c})) (h0 : ∀ z ∈ ball c ρ \ {c}, f z ≠ 0)
    (h1 : ∀ z ∈ ball c ρ \ {c}, f z ≠ 1) {C : ℝ}
    (hC : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → MapsTo g (ball 0 1) ({0, 1}ᶜ : Set ℂ) →
      ‖g 0‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ C)
    {t : ℝ} (ht : t + 2 * π ≤ Real.log ρ) (hft : ‖f (c + cexp t)‖ ≤ 1) :
    ∀ z, ‖z - c‖ = Real.exp t → ‖f z‖ ≤ C := by
  intro z hz
  set R : ℝ := Real.log ρ - t with hRdef
  have hR2 : 2 * π ≤ R := by linarith
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hR2
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hmem : ∀ u ∈ ball (0 : ℂ) 1, c + cexp (t + R * u) ∈ ball c ρ \ {c} := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_exp]
      have hre : (t + R * u : ℂ).re < Real.log ρ := by
        simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
        have : u.re < 1 := lt_of_le_of_lt (re_le_norm u) hu
        nlinarith
      calc Real.exp (t + R * u : ℂ).re < Real.exp (Real.log ρ) := Real.exp_lt_exp.2 hre
        _ = ρ := Real.exp_log hρ
    · simp [exp_ne_zero]
  have hzc : z - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact (Real.exp_pos t).ne' hz.symm
  set u : ℂ := (log (z - c) - t) / R with hudef
  have hlog : log (z - c) - t = (arg (z - c) : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im, hz, Real.log_exp]
  have hu : ‖u‖ ≤ 1 / 2 := by
    rw [hudef, hlog, norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
    have := abs_arg_le_pi (z - c)
    rw [Real.norm_eq_abs]
    linarith
  have hzu : c + cexp (t + R * u) = z := by
    rw [hudef, mul_div_cancel₀ _ hR', add_sub_cancel, exp_log hzc, add_sub_cancel]
  have key := hC (fun u => f (c + cexp (t + R * u)))
    (fun u hu => by
      have hopen : IsOpen (ball c ρ \ {c}) := isOpen_ball.sdiff isClosed_singleton
      exact ((hd.differentiableAt (hopen.mem_nhds (hmem u hu))).comp u
        ((((differentiableAt_id).const_mul _).const_add _).cexp.const_add c)).differentiableWithinAt)
    (fun u hu => by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨h0 _ (hmem u hu), h1 _ (hmem u hu)⟩)
    (by simpa using hft) u hu
  simpa only [hzu] using key

/-- The core of the great Picard theorem: a function holomorphic on a punctured disc and omitting
`0` and `1` there is meromorphic at the centre. -/
lemma meromorphicAt_of_omits_zero_one {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (ball c ρ \ {c})) (h0 : ∀ z ∈ ball c ρ \ {c}, f z ≠ 0)
    (h1 : ∀ z ∈ ball c ρ \ {c}, f z ≠ 1) : MeromorphicAt f c := by
  obtain ⟨C, -, hC⟩ := MilnorDynamics.schottky_bound (1 / 2) (by norm_num) (by norm_num) 1 zero_le_one
  set T : ℝ := Real.log ρ - 2 * π with hT
  -- if `|h| ≤ 1` at `c + e^{T - n}` for arbitrarily large `n`, then `h` is meromorphic at `c`
  have key : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c ρ \ {c}) → (∀ z ∈ ball c ρ \ {c}, h z ≠ 0) →
      (∀ z ∈ ball c ρ \ {c}, h z ≠ 1) →
      (∀ N : ℕ, ∃ n ≥ N, ‖h (c + cexp ((T - n : ℝ) : ℂ))‖ ≤ 1) → MeromorphicAt h c := by
    intro h hd h0 h1 hfreq
    have hcirc : ∀ n : ℕ, ‖h (c + cexp ((T - n : ℝ) : ℂ))‖ ≤ 1 →
        ∀ z, ‖z - c‖ = Real.exp (T - n) → ‖h z‖ ≤ C := fun n hn =>
      norm_le_on_sphere_of_omits hρ hd h0 h1 (fun g hg hm hg0 z hz => hC g hg hm hg0 z hz)
        (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) hn
    obtain ⟨n₀, -, hn₀⟩ := hfreq 0
    set r₀ := Real.exp (T - n₀) with hr₀
    have hr₀pos : 0 < r₀ := Real.exp_pos _
    have hr₀ρ : r₀ < ρ := by
      rw [hr₀, ← Real.exp_log hρ]
      apply Real.exp_lt_exp.2
      have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
      linarith [Real.pi_pos]
    have hbd : ∀ z ∈ ball c r₀ \ {c}, ‖h z‖ ≤ C := by
      rintro z ⟨hz, hzc⟩
      rw [mem_ball, dist_eq_norm] at hz
      have hd0 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
      obtain ⟨N, hN⟩ := exists_nat_gt (T - Real.log ‖z - c‖)
      obtain ⟨n, hnN, hn⟩ := hfreq N
      set r₁ := Real.exp (T - n) with hr₁
      have hr₁pos : 0 < r₁ := Real.exp_pos _
      have hr₁z : r₁ < ‖z - c‖ := by
        rw [hr₁, ← Real.exp_log hd0]
        apply Real.exp_lt_exp.2
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN
        linarith
      set A : Set ℂ := {w | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₀} with hA
      have hcont : Continuous fun w : ℂ => ‖w - c‖ := continuous_norm.comp (continuous_sub_right c)
      have hAo : IsOpen A := (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
      have hcl : closure A ⊆ {w | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₀} :=
        closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
          ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
      have hsub : closure A ⊆ ball c ρ \ {c} := fun w hw => by
        obtain ⟨hw1, hw2⟩ := hcl hw
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]; linarith
        · rintro rfl; simp at hw1; linarith
      have hAb : Bornology.IsBounded A :=
        (isBounded_ball (x := c) (r := r₀)).subset fun w hw => by
          rw [mem_ball, dist_eq_norm]; exact hw.2
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hAb (hd.mono hsub).diffContOnCl ?_
        (subset_closure ⟨hr₁z, hz⟩)
      intro w hw
      rw [hAo.frontier_eq] at hw
      obtain ⟨hw1, hw2⟩ := hcl hw.1
      have hnot : ¬ (r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₀) := hw.2
      rcases hw1.lt_or_eq with h1' | h1'
      · have : ‖w - c‖ = r₀ := le_antisymm hw2 (not_lt.1 fun h2' => hnot ⟨h1', h2'⟩)
        exact hcirc n₀ hn₀ w this
      · exact hcirc n hn w h1'.symm
    have hdiff := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr₀pos)
      (hd.mono (sdiff_subset_sdiff_left (ball_subset_ball hr₀ρ.le)))
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz⟩
    have han : AnalyticAt ℂ (Function.update h c (limUnder (𝓝[≠] c) h)) c :=
      hdiff.analyticAt (ball_mem_nhds c hr₀pos)
    exact han.meromorphicAt.congr (eventually_nhdsWithin_of_forall fun z hz =>
      Function.update_of_ne hz _ _)
  by_cases hA : ∀ N : ℕ, ∃ n ≥ N, ‖f (c + cexp ((T - n : ℝ) : ℂ))‖ ≤ 1
  · exact key f hd h0 h1 hA
  · push Not at hA
    obtain ⟨N, hN⟩ := hA
    have hinv := key (fun z => (f z)⁻¹)
      (fun z hz => ((hd z hz).inv (h0 z hz)))
      (fun z hz => inv_ne_zero (h0 z hz))
      (fun z hz h' => h1 z hz (inv_eq_one.1 h'))
      (fun N' => ⟨max N N', le_max_right _ _, by
        rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ (hN _ (le_max_left _ _))).le⟩)
    have e : (fun z => ((f z)⁻¹)⁻¹) = f := funext fun z => inv_inv _
    rw [← e]
    exact hinv.inv

/-- **Great Picard theorem.** If `f` is holomorphic on a punctured neighbourhood of `c` and omits
two distinct values there, then `f` is meromorphic at `c`: an isolated singularity at which two
values are omitted is removable or a pole, never essential. -/
theorem great_picard {f : ℂ → ℂ} {c a b : ℂ} (hab : a ≠ b)
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (ha : ∀ᶠ z in 𝓝[≠] c, f z ≠ a)
    (hb : ∀ᶠ z in 𝓝[≠] c, f z ≠ b) : MeromorphicAt f c := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨ρ, hρ, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hd.and (ha.and hb)))
  set g : ℂ → ℂ := fun z => (f z - a) / (b - a) with hgdef
  have hP' : ∀ z ∈ ball c ρ \ {c}, DifferentiableAt ℂ f z ∧ f z ≠ a ∧ f z ≠ b :=
    fun z hz => hP (mem_ball.1 hz.1) hz.2
  have hg := meromorphicAt_of_omits_zero_one hρ (f := g)
    (fun z hz => (((hP' z hz).1.sub_const a).div_const _).differentiableWithinAt)
    (fun z hz h => (hP' z hz).2.1 (by simpa [hgdef, hba, sub_eq_zero] using h))
    (fun z hz h => (hP' z hz).2.2 (by rw [hgdef, div_eq_one_iff_eq hba, sub_left_inj] at h; exact h))
  have e : (fun z => a + (b - a) * g z) = f := by
    funext z; simp only [hgdef]; field_simp; ring
  rw [← e]
  exact (MeromorphicAt.const a c).add ((MeromorphicAt.const (b - a) c).mul hg)

/-- **Great Picard theorem**, value form: near an essential singularity a holomorphic function takes
every value, with at most one exception, at points accumulating at the singularity. -/
theorem great_picard_frequently {f : ℂ → ℂ} {c : ℂ} (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hess : ¬ MeromorphicAt f c) {a b : ℂ} (hab : a ≠ b) :
    (∃ᶠ z in 𝓝[≠] c, f z = a) ∨ ∃ᶠ z in 𝓝[≠] c, f z = b := by
  by_contra h
  simp only [not_or, not_frequently] at h
  exact hess (great_picard hab hd h.1 h.2)

end ComplexAnalysisExtra
