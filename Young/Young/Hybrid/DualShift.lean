/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.DualExpand
import Young.Hybrid.GaussShift

/-!
# Shifting the dual weight past `s = 1/2` (Theorem 1.5, stage E)

The dual weight `∫_{(-ε)} w̃(s) D(s) x^{s-1}` is moved to `Re s = 1 - ε`. The only pole crossed
is that of `L(2 - 2s, χ₀)` at `s = 1/2`, and since `R(1/2, u) = 1` and `γ_{1/2}(u) = 1` its residue
is `w̃(1/2) (N/x)^{1/2} ∏_{p | M} (1 - 1/p) / 2`: exactly the elementary main term (`dual_shift`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

theorem norm_eulerFac_ge' {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ)
    {w : ℂ} (hw : δ ≤ w.re) :
    (1 - (2 : ℝ) ^ (-δ)) ^ #M.primeFactors ≤ ‖eulerFac M χs w‖ := by
  have h2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold eulerFac
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : ‖χs p * (p : ℂ) ^ (-w)‖ ≤ (2 : ℝ) ^ (-δ) := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos), neg_re]
    have h1 : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : (p : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    calc ‖χs p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      _ ≤ _ := by linarith
  have := norm_sub_norm_le (1 : ℂ) (χs p * (p : ℂ) ^ (-w))
  rw [norm_one] at this
  linarith

theorem differentiable_eulerFac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) :
    Differentiable ℂ (eulerFac M χs) := by
  intro w
  unfold eulerFac
  have : ∀ p ∈ M.primeFactors, DifferentiableAt ℂ (fun w ↦ 1 - χs p * (p : ℂ) ^ (-w)) w :=
    fun p hp ↦ (differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.2
        (Nat.prime_of_mem_primeFactors hp).ne_zero))))
  exact DifferentiableAt.fun_finsetProd this

/-- The half-plane `Re s < 1`. -/
def lowerHP : Set ℂ := {s | s.re < 1}

theorem isOpen_lowerHP : IsOpen lowerHP := isOpen_lt Complex.continuous_re continuous_const

theorem differentiableOn_Rfac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) :
    DifferentiableOn ℂ (fun s ↦ Rfac M χs s u) lowerHP := by
  intro s hs
  have hs' : s.re < 1 := hs
  unfold Rfac
  have d := differentiable_eulerFac M χs
  have d' := differentiable_eulerFac M χs⁻¹
  refine (((d _).comp s (differentiableAt_id.sub_const _)).mul
    ((d' _).comp s (differentiableAt_id.add_const _))).div
    (((d _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.sub_const _)).mul
    ((d' _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.add_const _)))
    (mul_ne_zero ?_ ?_) |>.differentiableWithinAt
  · exact eulerFac_ne_zero M χs (by simp; linarith)
  · exact eulerFac_ne_zero M χs⁻¹ (by simp; linarith)

theorem differentiableOn_gammaFac_dual (u : ℝ) :
    DifferentiableOn ℂ (fun s ↦ gammaFac (1 - s) u) lowerHP := by
  intro s hs
  have hs' : s.re < 1 := hs
  have e : (fun s ↦ gammaFac (1 - s) u) = fun s ↦
      Complex.Gammaℝ (1 - s + (u : ℂ) * I) * Complex.Gammaℝ (1 - s - (u : ℂ) * I) *
        ((Complex.Gammaℝ (1 - (1 - s) + (u : ℂ) * I))⁻¹ *
          (Complex.Gammaℝ (1 - (1 - s) - (u : ℂ) * I))⁻¹) := by
    ext s; unfold gammaFac; rw [div_eq_mul_inv, mul_inv]
  rw [e]
  have g1 : DifferentiableAt ℂ (fun s ↦ Complex.Gammaℝ (1 - s + (u : ℂ) * I)) s :=
    (hasDerivAt_Gammaℝ (by simp; linarith)).differentiableAt.comp s (by fun_prop)
  have g2 : DifferentiableAt ℂ (fun s ↦ Complex.Gammaℝ (1 - s - (u : ℂ) * I)) s :=
    (hasDerivAt_Gammaℝ (by simp; linarith)).differentiableAt.comp s (by fun_prop)
  have hi := Complex.differentiable_Gammaℝ_inv
  exact ((g1.mul g2).mul (((hi _).comp s (by fun_prop)).mul ((hi _).comp s (by fun_prop))))
    |>.differentiableWithinAt

/-- `γ_{1-s}(u)` on the strip `ε ≤ Re (1 - s) ≤ 3/2`. -/
theorem norm_gammaFac_strip {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (u : ℝ), -1 / 2 ≤ s.re → s.re ≤ 1 - ε →
      ‖gammaFac (1 - s) u‖ ≤ C * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_gammaFac_le_large (A := 3 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := norm_gammaFac_le hε hε2
  refine ⟨C₁ + C₂, by positivity, fun s u h1 h2 ↦ ?_⟩
  have e : 1 - s = ((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e]
  have hy : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hu : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hP : 1 ≤ (1 + |s.im|) * (1 + |u|) := by nlinarith
  rcases le_total (1 / 2) (1 - s.re) with h | h
  · have := h₁ (1 - s.re) (-s.im) u h (by linarith)
    rw [abs_neg] at this
    refine this.trans ?_
    have h3 : ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1) ≤ ((1 + |s.im|) * (1 + |u|)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    rw [Real.rpow_two] at h3
    calc C₁ * ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1)
        ≤ C₁ * ((1 + |s.im|) * (1 + |u|)) ^ 2 := mul_le_mul_of_nonneg_left h3 hC₁
      _ ≤ (C₁ + C₂) * ((1 + |s.im|) * (1 + |u|)) ^ 2 := by
          gcongr; linarith
      _ = _ := by ring
  · have := h₂ (1 - s.re) (-s.im) u (by linarith) h
    rw [abs_neg] at this
    refine this.trans ?_
    have h3 : (1 + |u|) ^ (2 * (1 - s.re) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
    calc C₂ * (1 + |s.im|) * (1 + |u|) ^ (2 * (1 - s.re) - 1) ≤ C₂ * (1 + |s.im|) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (C₁ + C₂) * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2 := by
          have : 1 + |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith
          have : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ hu
          calc C₂ * (1 + |s.im|) * 1 ≤ (C₁ + C₂) * 1 * (1 + |s.im|) ^ 2 := by
                rw [mul_one, mul_one]; gcongr; linarith
            _ ≤ _ := by gcongr

/-- `L(2 - 2s, χ₀)` on the strip, away from the real axis. -/
theorem norm_L0_strip (M : ℕ) [NeZero M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
      ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖ ≤ C * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, hCb⟩ := LFunctionTrivChar_growth M
  refine ⟨C * 26, by positivity, fun s h1 h2 h3 ↦ ?_⟩
  set w : ℂ := 2 * (1 - s)
  have hre : -1 / 2 ≤ w.re := by simp [w]; linarith
  have hwim : w.im = -2 * s.im := by simp [w]
  have hne : w ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [hwim] at this; simp at this; rw [this] at h3; simp at h3
    linarith
  have hn : ‖w‖ ≤ 4 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im w
    have hr : |w.re| ≤ 3 := by
      simp only [w]; rw [abs_le]; simp; constructor <;> linarith
    rw [hwim, abs_mul] at this; norm_num at this
    linarith
  have hinv : ‖w - 1‖⁻¹ ≤ 1 := by
    have : 1 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      rw [sub_im, hwim, one_im, sub_zero, abs_mul] at this; norm_num at this
      linarith
    exact inv_le_one_of_one_le₀ this
  refine (hCb w hre hne).trans ?_
  have hy : 0 ≤ |s.im| := abs_nonneg _
  have : (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ 26 * (1 + |s.im|) ^ 2 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith
  calc C * ((1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹) ≤ C * (26 * (1 + |s.im|) ^ 2) :=
        mul_le_mul_of_nonneg_left this hC
    _ = C * 26 * (1 + |s.im|) ^ 2 := by ring

theorem sqrt_mul_inv_eq {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    (N * x) ^ (1 / 2 : ℝ) * x⁻¹ = (N / x) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hN.le, Real.sqrt_div' _ hx.le]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rw [eq_div_iff hs.ne', mul_assoc, mul_assoc, inv_mul_eq_div, ← mul_div_assoc, hxx,
    div_self hx.ne', mul_one]

/-- **Shifting the dual weight past `s = 1/2`.** -/
theorem dual_shift {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFac q M χs u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  set X : ℝ := N * x with hXdef
  have hX : 0 < X := mul_pos hN hxR
  set L₀ := DirichletCharacter.LFunctionTrivChar M
  set L₁ := DirichletCharacter.LFunctionTrivChar₁ M with hL₁
  set Z : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ * (Rfac M χs s u * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) *
    L₀ (2 * (1 - s)) with hZdef
  set E : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ *
    (Rfac M χs s u * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) * (-(L₁ (2 * (1 - s))) / 2)
    with hEdef
  have key : ∀ s : ℂ, gwM s * (dualFac q M χs u N s * (x : ℂ) ^ (-(1 - s))) =
      gwM s * (X : ℂ) ^ s * Z s := by
    intro s
    have h1 : ((X : ℝ) : ℂ) ^ s = (N : ℂ) ^ s * (x : ℂ) ^ s := by
      rw [hXdef, ofReal_mul, mul_cpow_ofReal_nonneg hN.le hxR.le, ofReal_natCast]
    have h2 : (x : ℂ) ^ (-(1 - s)) = (x : ℂ) ^ s * (x : ℂ)⁻¹ := by
      rw [show -(1 - s) = s + (-1 : ℂ) by ring, cpow_add _ _ hx0, cpow_neg_one]
    rw [h1, h2]
    simp only [hZdef, dualFac]
    ring
  simp only [key]
  have hZ : ∀ s ∈ lowerHP, s ≠ ((1 / 2 : ℝ) : ℂ) → Z s = (s - ((1 / 2 : ℝ) : ℂ))⁻¹ * E s + 0 := by
    intro s _ hs
    have h2 : 2 * (1 - s) ≠ 1 := fun h ↦ hs (by push_cast; linear_combination -h / 2)
    have hs' : s - ((1 / 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hs
    simp only [hZdef, hEdef, hL₁]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne h2, add_zero]
    field_simp
    push_cast
    ring
  have hE : DifferentiableOn ℂ E lowerHP := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    have hL₁d : Differentiable ℂ L₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ M
    have hq' : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (1 - 2 * s)) := fun s ↦
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hq0)
    have hL' : Differentiable ℂ (fun s ↦ -(L₁ (2 * (1 - s))) / 2) := fun s ↦
      ((hL₁d _).comp s (by fun_prop)).neg.div_const 2
    exact ((differentiableOn_const _).mul ((differentiableOn_Rfac M χs u).mul
      (hq'.differentiableOn.mul (differentiableOn_gammaFac_dual u)))).mul hL'.differentiableOn
  -- strip bound
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_strip hε hε2.le
  obtain ⟨CL, hCL, hL⟩ := norm_L0_strip M
  set EB := ∏ p ∈ M.primeFactors, (1 + (p : ℝ))
  set Lb := (1 - (2 : ℝ) ^ (-ε)) ^ #M.primeFactors
  have hLb : 0 < Lb := pow_pos (by
    have : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith) _
  have hbound : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → 1 ≤ |s.im| →
      ‖Z s‖ ≤ (EB ^ 2 / Lb ^ 2 * (q : ℝ) ^ (1 + 2 * ε) * (Cg * (1 + |u|) ^ 2) * CL) *
        (1 + |s.im|) ^ 4 := by
    intro s h1 h2 h3
    have hR : ‖Rfac M χs s u‖ ≤ EB ^ 2 / Lb ^ 2 := by
      unfold Rfac
      rw [norm_div, norm_mul, norm_mul]
      have a1 := norm_eulerFac_le M χs (w := s - (u : ℂ) * I) (by simp; linarith)
      have a2 := norm_eulerFac_le M χs⁻¹ (w := s + (u : ℂ) * I) (by simp; linarith)
      have b1 := norm_eulerFac_ge' M χs hε (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
      have b2 := norm_eulerFac_ge' M χs⁻¹ hε (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
      rw [div_le_div_iff₀ (mul_pos (hLb.trans_le b1) (hLb.trans_le b2)) (by positivity)]
      calc ‖eulerFac M χs (s - (u : ℂ) * I)‖ * ‖eulerFac M χs⁻¹ (s + (u : ℂ) * I)‖ * Lb ^ 2
          ≤ EB * EB * Lb ^ 2 := by gcongr
        _ ≤ EB ^ 2 * (‖eulerFac M χs (1 - s - (u : ℂ) * I)‖ *
              ‖eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I)‖) := by
            rw [sq, sq]
            have hEB : 0 ≤ EB := le_trans (norm_nonneg _) a1
            have := mul_le_mul b1 b2 hLb.le (norm_nonneg _)
            nlinarith [mul_nonneg hEB hEB]
    have hq : ‖(q : ℂ) ^ (1 - 2 * s)‖ ≤ (q : ℝ) ^ (1 + 2 * ε) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
    have hxi : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)
    have hγ := hg s u (by linarith) h2
    have hL0 := hL s (by linarith) (by linarith) h3
    simp only [hZdef, norm_mul]
    have hy : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(x : ℂ)⁻¹‖ * (‖Rfac M χs s u‖ * (‖(q : ℂ) ^ (1 - 2 * s)‖ * ‖gammaFac (1 - s) u‖)) *
          ‖L₀ (2 * (1 - s))‖
        ≤ 1 * (EB ^ 2 / Lb ^ 2 * ((q : ℝ) ^ (1 + 2 * ε) *
            (Cg * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2))) * (CL * (1 + |s.im|) ^ 2) := by
          gcongr
      _ = _ := by ring
  have hshift := gauss_shift (X := X) (σ₀ := -ε) (σ₁ := 1 - ε) (s₀ := 1 / 2) hX (by linarith)
    (by linarith) isOpen_lowerHP (fun s hs ↦ show s.re < 1 by linarith [hs.2]) hZ hE
    (differentiableOn_const 0) hbound
  rw [hshift]
  -- the residue
  have hR1 : Rfac M χs (1 / 2) u = 1 := by
    unfold Rfac
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    exact div_self (mul_ne_zero (eulerFac_ne_zero M χs (by simp)) (eulerFac_ne_zero M χs⁻¹
      (by simp)))
  have hres : L₁ (2 * (1 - 1 / 2)) = ∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹) := by
    rw [hL₁, show (2 : ℂ) * (1 - 1 / 2) = 1 by norm_num]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_self]
  have hγ : gammaFac (1 - 1 / 2) u = 1 := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact gammaFac_half u
  have hsq := sqrt_mul_inv_eq hN hxR
  have hX2 : ((X : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) = (((N * x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hXdef, ofReal_cpow (by positivity)]
  have hNx : (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) = (((N / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
  have hEv : gwM ((1 / 2 : ℝ) : ℂ) * (X : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) * E ((1 / 2 : ℝ) : ℂ) =
      -(gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) := by
    rw [hX2, hNx, ← hsq]
    simp only [hEdef]
    have e : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; ring
    rw [e, hR1, hγ, hres, show (1 : ℂ) - 2 * (1 / 2) = 0 by norm_num, cpow_zero]
    push_cast
    ring
  rw [hEv]
  ring

end Young.Hybrid
