/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairSplit

/-!
# The dual factor on the line `Re s = 1 - ε` (Theorem 1.5, stage E2)

On `s = 1 - ε + iy` the numerator-free dual factor `D₀(s)` is jointly continuous in `(y, u)`
(`continuous_dualFac0_joint`) and bounded uniformly in `u` by `C N^{1-ε} q^{2ε-1} (1 + |y|)^3`
(`norm_dualFac0_one_sub_le`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- The point `1 - ε + iy`. -/
noncomputable def lineS (ε y : ℝ) : ℂ := ((1 - ε : ℝ) : ℂ) + y * I

theorem lineS_re (ε y : ℝ) : (lineS ε y).re = 1 - ε := by simp [lineS]

theorem one_sub_lineS (ε y : ℝ) : 1 - lineS ε y = (ε : ℂ) + ((-y : ℝ) : ℂ) * I := by
  unfold lineS; push_cast; ring

theorem continuous_lineS (ε : ℝ) : Continuous (lineS ε) := by unfold lineS; fun_prop

theorem continuous_Gammaℝ_right {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hre : ∀ p, 0 < (f p).re) :
    Continuous fun p ↦ Complex.Gammaℝ (f p) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (differentiableAt_Gammaℝ_of_re_pos (hre p)).continuousAt.comp hf.continuousAt
where
  differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s :=
    (hasDerivAt_Gammaℝ hs).differentiableAt

theorem continuous_gammaFac_joint {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ ↦ gammaFac (1 - lineS ε p.1) p.2 := by
  unfold gammaFac
  simp only [div_eq_mul_inv, mul_inv]
  have hi : ∀ f : ℝ × ℝ → ℂ, Continuous f → Continuous fun p ↦ (Complex.Gammaℝ (f p))⁻¹ :=
    fun f hf ↦ Complex.differentiable_Gammaℝ_inv.continuous.comp hf
  have hl := continuous_lineS ε
  refine ((continuous_Gammaℝ_right ?_ ?_).mul (continuous_Gammaℝ_right ?_ ?_)).mul
    ((hi _ ?_).mul (hi _ ?_))
  · exact (continuous_const.sub (hl.comp continuous_fst)).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · intro p; simp [lineS]; linarith
  · exact (continuous_const.sub (hl.comp continuous_fst)).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · intro p; simp [lineS]; linarith
  · exact (continuous_const.sub (continuous_const.sub (hl.comp continuous_fst))).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact (continuous_const.sub (continuous_const.sub (hl.comp continuous_fst))).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem continuous_H0_joint {q : ℕ} (M : ℕ) (ξ : DirichletCharacter ℂ q) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ ↦ H0 M ξ p.2 (lineS ε p.1) := by
  unfold H0
  have hl := continuous_lineS ε
  have c : ∀ (χ : DirichletCharacter ℂ q) (f : ℝ × ℝ → ℂ), Continuous f →
      Continuous fun p ↦ eulerFac M χ (f p) := by
    intro χ f hf
    unfold eulerFac
    refine continuous_finsetProd _ fun p hp ↦ continuous_const.sub (continuous_const.mul ?_)
    exact hf.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero))
  refine Continuous.inv₀ ((c ξ _ ?_).mul (c ξ⁻¹ _ ?_)) fun p ↦ mul_ne_zero ?_ ?_
  · exact (continuous_const.sub (hl.comp continuous_fst)).sub
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact (continuous_const.sub (hl.comp continuous_fst)).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact eulerFac_ne_zero M ξ (by simp [lineS]; linarith)
  · exact eulerFac_ne_zero M ξ⁻¹ (by simp [lineS]; linarith)

theorem LFunctionTrivChar_line_ne_one {ε : ℝ} (hε2 : ε < 1 / 2) (y : ℝ) :
    2 * (1 - lineS ε y) ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h
  simp [lineS] at this
  linarith

theorem continuous_L0_line (M : ℕ) [NeZero M] {ε : ℝ} (hε2 : ε < 1 / 2) :
    Continuous fun y : ℝ ↦ DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ((DirichletCharacter.differentiableAt_LFunction _ _
    (Or.inl (LFunctionTrivChar_line_ne_one hε2 y))).continuousAt).comp
      (f := fun y : ℝ ↦ 2 * (1 - lineS ε y)) (by unfold lineS; fun_prop)

/-- **Joint continuity of `D₀` on the line `Re s = 1 - ε`.** -/
theorem continuous_dualFac0_joint {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Continuous fun p : ℝ × ℝ ↦ dualFac0 q M ξ p.2 N (lineS ε p.1) := by
  have e : ∀ p : ℝ × ℝ, dualFac0 q M ξ p.2 N (lineS ε p.1) =
      (N : ℂ) ^ lineS ε p.1 * ((q : ℂ) ^ (1 - 2 * lineS ε p.1) * gammaFac (1 - lineS ε p.1) p.2) *
        DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε p.1)) * H0 M ξ p.2 (lineS ε p.1) := by
    intro p; unfold dualFac0 H0; rw [div_eq_mul_inv]
  simp only [e]
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hl := (continuous_lineS ε).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  refine (((hl.const_cpow (Or.inl hN0)).mul
    (((continuous_const.sub (continuous_const.mul hl)).const_cpow (Or.inl hq0)).mul
      (continuous_gammaFac_joint hε))).mul
    ((continuous_L0_line M hε2).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))).mul (continuous_H0_joint M ξ hε)

/-- **The bound for `D₀` on the line `Re s = 1 - ε`**, uniform in `u`. -/
theorem norm_dualFac0_one_sub_le {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N y : ℝ), 0 < N →
      ‖dualFac0 q M ξ u N (lineS ε y)‖ ≤ C * N ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1) * (1 + |y|) ^ 3 := by
  obtain ⟨Cγ, hCγ, hγ⟩ := norm_gammaFac_le hε hε2.le
  obtain ⟨CL, hCL, hL⟩ := LFunctionTrivChar_growth M
  set CH := ((1 - (2 : ℝ) ^ (-ε)) ^ (M.primeFactors.card))⁻¹ ^ 2 with hCH
  have hCH0 : 0 ≤ CH := by
    have : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 ≤ 1 - (2 : ℝ) ^ (-ε) := by linarith
    positivity
  set K := 4 + (1 - 2 * ε)⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - 2 * ε := by linarith
    have : 0 < (1 - 2 * ε)⁻¹ := by positivity
    simp only [hK]; linarith
  refine ⟨Cγ * (CL * (25 * K)) * CH, by positivity, fun u N y hN ↦ ?_⟩
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have e : dualFac0 q M ξ u N (lineS ε y) =
      (N : ℂ) ^ lineS ε y * ((q : ℂ) ^ (1 - 2 * lineS ε y) * gammaFac (1 - lineS ε y) u) *
        DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y)) * H0 M ξ u (lineS ε y) := by
    unfold dualFac0 H0; rw [div_eq_mul_inv]
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul]
  -- the pieces
  have h1 : ‖(N : ℂ) ^ lineS ε y‖ = N ^ (1 - ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, lineS_re]
  have h2 : ‖(q : ℂ) ^ (1 - 2 * lineS ε y)‖ = (q : ℝ) ^ (2 * ε - 1) := by
    rw [show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))]
    congr 1; simp [lineS]; ring
  have h3 : ‖gammaFac (1 - lineS ε y) u‖ ≤ Cγ * (1 + |y|) := by
    rw [one_sub_lineS]
    have := hγ ε (-y) u le_rfl hε2.le
    rw [abs_neg] at this
    refine this.trans ?_
    have : (1 + |u|) ^ (2 * ε - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by linarith)
    calc Cγ * (1 + |y|) * (1 + |u|) ^ (2 * ε - 1) ≤ Cγ * (1 + |y|) * 1 := by gcongr
      _ = _ := mul_one _
  have h4 : ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y))‖ ≤
      CL * (25 * K) * (1 + |y|) ^ 2 := by
    set w := 2 * (1 - lineS ε y) with hw
    have hwre : w.re = 2 * ε := by simp [w, lineS]
    have hwim : w.im = -2 * y := by simp [w, lineS]
    refine (hL w (by rw [hwre]; linarith) (LFunctionTrivChar_line_ne_one hε2 y)).trans ?_
    have hn : ‖w‖ ≤ 1 + 2 * |y| := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [hwre, hwim, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hε]
      linarith
    have hinv : ‖w - 1‖⁻¹ ≤ (1 - 2 * ε)⁻¹ := by
      have : 1 - 2 * ε ≤ ‖w - 1‖ := by
        have := Complex.abs_re_le_norm (w - 1)
        rw [sub_re, hwre, one_re, abs_of_neg (by linarith)] at this
        linarith
      exact inv_anti₀ (by linarith) this
    have hy : 0 ≤ |y| := abs_nonneg _
    have hy1 : 1 ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith)
    have hinv0 : 0 < (1 - 2 * ε)⁻¹ := by
      have : 0 < 1 - 2 * ε := by linarith
      positivity
    have hK4 : 4 ≤ K := by simp only [hK]; linarith
    have hKi : (1 - 2 * ε)⁻¹ ≤ K := by simp only [hK]; linarith
    have : (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ 25 * K * (1 + |y|) ^ 2 := by
      have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
      have a : (1 + ‖w‖) ^ 2 ≤ 4 * (1 + |y|) ^ 2 := by nlinarith
      have b : (1 - 2 * ε)⁻¹ ≤ K * (1 + |y|) ^ 2 := by nlinarith
      have c : 4 * (1 + |y|) ^ 2 ≤ K * (1 + |y|) ^ 2 := by nlinarith
      nlinarith
    calc CL * ((1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹) ≤ CL * (25 * K * (1 + |y|) ^ 2) :=
          mul_le_mul_of_nonneg_left this hCL
      _ = _ := by ring
  have h5 : ‖H0 M ξ u (lineS ε y)‖ ≤ CH := norm_H0_le M ξ u hε (by rw [lineS_re])
  rw [h1, h2]
  have hy : 0 ≤ |y| := abs_nonneg _
  calc N ^ (1 - ε) * ((q : ℝ) ^ (2 * ε - 1) * ‖gammaFac (1 - lineS ε y) u‖) *
        ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - lineS ε y))‖ * ‖H0 M ξ u (lineS ε y)‖
      ≤ N ^ (1 - ε) * ((q : ℝ) ^ (2 * ε - 1) * (Cγ * (1 + |y|))) *
        (CL * (25 * K) * (1 + |y|) ^ 2) * CH := by gcongr
    _ = _ := by ring

end Young.Hybrid
