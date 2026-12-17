/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.E2Int
import Young.Hybrid.ArchSep
import Young.Hybrid.GaussShift

/-!
# Helpers for the shifted-line bilinear bound (Theorem 1.5, stage E2)

Bounds and continuity of the integrand `e2Int`, the side factors `a^{1-2s} ∏_{p | a} (1 - p^{2s-2})`
(`sideA`), `ζ(2 - 2s)` on the line, and the Fourier transform of the localized gamma factor.
-/

open Complex MeasureTheory Finset
open scoped FourierTransform ContDiff

namespace Young.Hybrid

/-- The side factor `a^{1-2s} ∏_{p | a} (1 - p^{-(2-2s)})` at `s = 1 - ε + iy`. -/
noncomputable def sideA (n : ℕ) (ε y : ℝ) : ℂ :=
  (n : ℂ) ^ (1 - 2 * lineS ε y) * ∏ p ∈ n.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))

theorem norm_one_sub_prime_cpow_le {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ‖1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y)))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_natCast_cpow_of_pos hp.pos]
  have : (p : ℝ) ^ (-(2 * (1 - lineS ε y))).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by simp [lineS]; linarith)
  linarith

theorem norm_prod_one_sub_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ‖∏ p ∈ n.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))‖ ≤ 2 ^ n.primeFactors.card := by
  rw [norm_prod, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun p hp ↦ norm_one_sub_prime_cpow_le (Nat.prime_of_mem_primeFactors hp) hε y

theorem norm_sideA_le {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ‖sideA n ε y‖ ≤ (n : ℝ) ^ (2 * ε - 1) * 2 ^ n.primeFactors.card := by
  unfold sideA
  rw [norm_mul, show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  have e : (1 - 2 * lineS ε y).re = 2 * ε - 1 := by simp [lineS]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (norm_prod_one_sub_le n hε y) (by positivity)

theorem norm_zeta_line_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖riemannZeta (2 * (1 - lineS ε y))‖ ≤ C * (1 + |y|) ^ 2 := by
  obtain ⟨Cz, hCz, hz⟩ := zeta_growth
  set K := 4 + (1 - 2 * ε)⁻¹ with hK
  have hinv0 : 0 < (1 - 2 * ε)⁻¹ := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have hK4 : 4 ≤ K := by simp only [hK]; linarith
  have hKi : (1 - 2 * ε)⁻¹ ≤ K := by simp only [hK]; linarith
  refine ⟨(Cz + 1) * (25 * K), by positivity, fun y ↦ ?_⟩
  set w := 2 * (1 - lineS ε y) with hw
  have hwre : w.re = 2 * ε := by simp [w, lineS]
  have hwim : w.im = -2 * y := by simp [w, lineS]
  refine (hz w (by rw [hwre]; linarith) (LFunctionTrivChar_line_ne_one hε2 y)).trans ?_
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
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have a : (1 + ‖w‖) ^ 2 ≤ 4 * (1 + |y|) ^ 2 := by nlinarith
  have b : (1 - 2 * ε)⁻¹ ≤ K * (1 + |y|) ^ 2 := by nlinarith
  have c : 4 * (1 + |y|) ^ 2 ≤ K * (1 + |y|) ^ 2 := by nlinarith
  calc Cz * (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ Cz * (K * (1 + |y|) ^ 2) + K * (1 + |y|) ^ 2 := by
        gcongr <;> linarith
    _ ≤ (Cz + 1) * (25 * K) * (1 + |y|) ^ 2 := by
        have : 0 ≤ K * (1 + |y|) ^ 2 := by positivity
        nlinarith

theorem integrable_norm_gwM_pow (ε : ℝ) (n : ℕ) :
    Integrable fun y : ℝ ↦ ‖gwM (lineS ε y)‖ * (1 + |y|) ^ n := by
  obtain ⟨C, hC, hb⟩ := norm_gwM_mul_pow_le (n + 2) |1 - ε|
  have hg : Continuous fun y : ℝ ↦ gwM (lineS ε y) * (((1 + |y|) ^ n : ℝ) : ℂ) :=
    (continuous_gwM_line (1 - ε)).mul (by fun_prop)
  have := (integrable_of_decay_g hg (K := C) (p := 2) le_rfl fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, ← pow_add]
    exact hb (1 - ε) y le_rfl).norm
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem continuous_fourier_gfLoc {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ x ∈ tsupport φ, |x| ≤ 2) {T' : ℝ} (hT : 0 < T') :
    Continuous (𝓕 (gfLoc s φ T')) := by
  have hc : ContDiff ℝ ∞ (gfLoc s φ T') := contDiff_gfLoc h0 h1 hφ T'
  have hcs : HasCompactSupport (gfLoc s φ T') := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T')) (b := 2 * T')) fun r hr ↦ ?_
    have hr' : r / T' ∉ tsupport φ := fun h ↦ hr (by
      have := hsupp _ h
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT] at this
      exact abs_le.mp (by linarith))
    simp [gfLoc, (scaled_vanish hr').1]
  have := (𝓕 (hcs.toSchwartzMap hc)).continuous
  rwa [SchwartzMap.fourier_coe] at this

/-! ### The integrand `e2Int` -/

theorem norm_e2Int_le {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) (C : Finset CopPair) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u y, ‖e2Int q M hqM ξ u N' ε s₁ s₂ C y‖ ≤
      K * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3) := by
  obtain ⟨Cd, hCd, hb⟩ := norm_dualFac0_one_sub_le (M := M) ξ hε hε2
  set Kd := Cd * N' ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1)
  refine ⟨1 / (2 * Real.pi) * Kd * C.card, by positivity, fun u y ↦ ?_⟩
  unfold e2Int
  have hS : ‖∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
      ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))‖ ≤ C.card := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ C, ‖pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
          ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))‖ ≤ ∑ c ∈ C, (1 : ℝ) := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [norm_mul]
          exact mul_le_one₀ (norm_pairCoef_le _ _ _) (norm_nonneg _)
            (norm_natCast_cpow_line_le (xc_pos c) hε y)
      _ = C.card := by simp
  have hm := norm_mobCoef_le ξ u h₁ h₂
  have hd := hb u N' y hN
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hπ]
  have hy : 0 ≤ (1 + |y|) ^ 3 := by positivity
  calc 1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ *
        (‖dualFac0 q M ξ u N' (lineS ε y)‖ * ‖mobCoef ξ u s₁ s₂‖ * ‖_‖)
      ≤ 1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ * (Kd * (1 + |y|) ^ 3 * 1 * C.card) := by
        gcongr
    _ = _ := by ring

theorem continuous_mobCoef {q : ℕ} (ξ : DirichletCharacter ℂ q) {M : ℕ} {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) :
    Continuous fun u : ℝ ↦ mobCoef ξ u s₁ s₂ := by
  unfold mobCoef
  have n1 : ((primeProd s₁ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast primeProd_ne_zero h₁
  have n2 : ((primeProd s₂ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast primeProd_ne_zero h₂
  exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl n1))).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl n2))

theorem continuous_pairCoef {M : ℕ} (χ : DirichletCharacter ℂ M) (i : ℕ × ℕ) :
    Continuous fun u : ℝ ↦ pairCoef χ u i := by
  unfold pairCoef
  have n1 : (((i.1 + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.1
  have n2 : (((i.2 + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.2
  exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl n1))).mul
    (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl n2)))

theorem continuous_e2Int {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) (C : Finset CopPair) :
    Continuous fun p : ℝ × ℝ ↦ e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1 := by
  unfold e2Int
  have hl := (continuous_lineS ε).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  refine (continuous_const.mul ((continuous_gwM_line (1 - ε)).comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))).mul ?_
  refine ((continuous_dualFac0_joint (M := M) ξ hN hε hε2).mul
    ((continuous_mobCoef ξ h₁ h₂).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)))).mul ?_
  refine continuous_finsetSum _ fun c _ ↦ ?_
  exact ((continuous_pairCoef _ c.1).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).mul
    (Continuous.const_cpow (continuous_const.sub hl).neg (Or.inl (by exact_mod_cast (xc_pos c).ne')))

end Young.Hybrid
