/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.DualMobius

/-!
# The tail of the dual sum (Theorem 1.5, stage E)

Moving the numerator-free dual weight `∫_{(-ε)} w̃(s) D₀(s) x^{s-1}` far to the left, to
`Re s = -A`, crosses no poles and shows
`|W(x)| ≪_A 4^{ω(M)} N^{-A} q^{1+2A} (1 + |u|)^{1+2A} x^{-1-A}` (`dual_tail0`):
the dual sum may be truncated at `x ≍ q² (1 + |u|)² / N` up to a power saving.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-- The half-plane `Re s < 1/2`. -/
def halfHP : Set ℂ := {s | s.re < 1 / 2}

theorem isOpen_halfHP : IsOpen halfHP := isOpen_lt Complex.continuous_re continuous_const

theorem halfHP_subset : halfHP ⊆ lowerHP := fun s hs ↦ by
  have : s.re < 1 / 2 := hs; show s.re < 1; linarith

theorem norm_H0_le_one {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) {s : ℂ}
    (hs : s.re ≤ 0) : ‖H0 M χs u s‖ ≤ 4 ^ #M.primeFactors := by
  unfold H0
  rw [norm_inv, norm_mul]
  have b1 := norm_eulerFac_ge M χs (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
  have b2 := norm_eulerFac_ge M χs⁻¹ (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
  have hp : (0 : ℝ) < (1 / 2) ^ #M.primeFactors * (1 / 2) ^ #M.primeFactors := by positivity
  calc (‖eulerFac M χs (1 - s - (u : ℂ) * I)‖ * ‖eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I)‖)⁻¹
      ≤ ((1 / 2 : ℝ) ^ #M.primeFactors * (1 / 2) ^ #M.primeFactors)⁻¹ :=
        inv_anti₀ hp (mul_le_mul b1 b2 (by positivity) (norm_nonneg _))
    _ = 4 ^ #M.primeFactors := by
        rw [← mul_pow, ← inv_pow]; norm_num

/-- `γ_{1-s}(u)` for `-A ≤ Re s ≤ 0`. -/
theorem norm_gammaFac_left (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (u : ℝ), -(A : ℝ) ≤ s.re → s.re ≤ 0 →
      ‖gammaFac (1 - s) u‖ ≤ C * (1 + |u|) ^ (1 + 2 * A) * (1 + |s.im|) ^ (1 + 2 * A) := by
  obtain ⟨C, hC, hb⟩ := norm_gammaFac_le_large (A := 1 + A) (by
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    linarith)
  refine ⟨C, hC, fun s u h1 h2 ↦ ?_⟩
  have e : 1 - s = ((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e]
  have := hb (1 - s.re) (-s.im) u (by linarith) (by linarith)
  rw [abs_neg] at this
  refine this.trans ?_
  have hP : 1 ≤ (1 + |s.im|) * (1 + |u|) := by nlinarith [abs_nonneg s.im, abs_nonneg u]
  have h3 : ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1) ≤
      ((1 + |s.im|) * (1 + |u|)) ^ ((1 + 2 * A : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
  rw [Real.rpow_natCast] at h3
  calc C * ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1)
      ≤ C * ((1 + |s.im|) * (1 + |u|)) ^ (1 + 2 * A) := mul_le_mul_of_nonneg_left h3 hC
    _ = _ := by rw [mul_pow]; ring

/-- **The dual tail bound.** -/
theorem dual_tail0 (A : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
      (u N ε : ℝ) (x : ℕ), 0 < N → 0 < ε → ε < 1 / 2 → 0 < x →
      ‖∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
          (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))‖ ≤
        K * 4 ^ #M.primeFactors * N ^ (-(A : ℝ)) * (q : ℝ) ^ (1 + 2 * A) *
          (1 + |u|) ^ (1 + 2 * A) * (x : ℝ) ^ (-(1 + A : ℝ)) := by
  obtain ⟨Cγ, hCγ, hγ⟩ := norm_gammaFac_left A
  obtain ⟨Cw, hCw, hw⟩ := norm_gwM_mul_pow_le (1 + 2 * A + 2) A
  set G : ℝ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ))
  have hGi : Integrable fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    refine integrable_one_add_norm ?_
    simp only [Module.finrank_self, Nat.cast_one]; norm_num
  have hG : 0 ≤ G := integral_nonneg fun _ ↦ by positivity
  refine ⟨Cγ * zeta2 * Cw * G, by have := zeta2_nonneg; positivity, ?_⟩
  intro q M _ _ χs u N ε x hN hε hε2 hx
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hA0 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set X : ℝ := N * x with hXdef
  have hX : 0 < X := mul_pos hN hxR
  set L₀ := DirichletCharacter.LFunctionTrivChar M
  set Z : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ * H0 M χs u s *
    ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) * L₀ (2 * (1 - s)) with hZdef
  have key : ∀ s : ℂ, gwM s * (dualFac0 q M χs u N s * (x : ℂ) ^ (-(1 - s))) =
      gwM s * (X : ℂ) ^ s * Z s := by
    intro s
    have h1 : ((X : ℝ) : ℂ) ^ s = (N : ℂ) ^ s * (x : ℂ) ^ s := by
      rw [hXdef, ofReal_mul, mul_cpow_ofReal_nonneg hN.le hxR.le, ofReal_natCast]
    have h2 : (x : ℂ) ^ (-(1 - s)) = (x : ℂ) ^ s * (x : ℂ)⁻¹ := by
      rw [show -(1 - s) = s + (-1 : ℂ) by ring, cpow_add _ _ hx0, cpow_neg_one]
    rw [h1, h2, dualFac0_eq]
    simp only [hZdef, dualFacH]
    ring
  simp only [key]
  -- shift to `Re s = -A`
  have hZd : DifferentiableOn ℂ Z halfHP := by
    have hq' : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (1 - 2 * s)) := fun s ↦
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hq0)
    have hL : DifferentiableOn ℂ (fun s ↦ L₀ (2 * (1 - s))) halfHP := by
      intro s hs
      have hs' : s.re < 1 / 2 := hs
      refine (DifferentiableAt.comp s (DirichletCharacter.differentiableAt_LFunction _ _
        (Or.inl fun h ↦ ?_)) (by fun_prop)).differentiableWithinAt
      have := congrArg Complex.re h; simp at this; linarith
    exact (((differentiableOn_const _).mul ((differentiableOn_H0 M χs u).mono halfHP_subset)).mul
      (hq'.differentiableOn.mul ((differentiableOn_gammaFac_dual u).mono halfHP_subset))).mul hL
  have hbound : ∀ s : ℂ, -(A : ℝ) ≤ s.re → s.re ≤ -ε → 1 ≤ |s.im| →
      ‖Z s‖ ≤ (4 ^ #M.primeFactors * (q : ℝ) ^ (1 + 2 * A) * (Cγ * (1 + |u|) ^ (1 + 2 * A)) *
        zeta2) * (1 + |s.im|) ^ (1 + 2 * A) := by
    intro s h1 h2 _
    have hxi : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)
    have hH := norm_H0_le_one M χs u (s := s) (by linarith)
    have hq : ‖(q : ℂ) ^ (1 - 2 * s)‖ ≤ (q : ℝ) ^ (1 + 2 * A) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
    have hg := hγ s u h1 (by linarith)
    have hL := norm_LFunctionTrivChar_two_le M (w := 1 - s) (by simp; linarith)
    simp only [hZdef, norm_mul]
    calc ‖(x : ℂ)⁻¹‖ * ‖H0 M χs u s‖ * (‖(q : ℂ) ^ (1 - 2 * s)‖ * ‖gammaFac (1 - s) u‖) *
          ‖L₀ (2 * (1 - s))‖
        ≤ 1 * 4 ^ #M.primeFactors * ((q : ℝ) ^ (1 + 2 * A) *
            (Cγ * (1 + |u|) ^ (1 + 2 * A) * (1 + |s.im|) ^ (1 + 2 * A))) * zeta2 := by
          gcongr
      _ = _ := by ring
  have hshift := gauss_shift (X := X) (σ₀ := -(A : ℝ)) (σ₁ := -ε) (s₀ := (-(A : ℝ) - ε) / 2) hX
    (by linarith) (by linarith) isOpen_halfHP
    (fun s hs ↦ show s.re < 1 / 2 by linarith [hs.2]) (E := 0) (F := Z)
    (fun s _ _ ↦ by simp) (differentiableOn_const 0) hZd hbound
  simp only [Pi.zero_apply, mul_zero, zero_add] at hshift
  rw [hshift]
  -- bound on `Re s = -A`
  set B : ℝ := 4 ^ #M.primeFactors * N ^ (-(A : ℝ)) * (q : ℝ) ^ (1 + 2 * A) *
    (Cγ * (1 + |u|) ^ (1 + 2 * A)) * zeta2 * (x : ℝ) ^ (-(1 + A : ℝ))
  have hB : 0 ≤ B := by have := zeta2_nonneg; positivity
  refine (norm_integral_le_of_norm_le (hGi.const_mul (B * Cw))
    (Filter.Eventually.of_forall fun t ↦ ?_)).trans ?_
  · set s : ℂ := ((-(A : ℝ) : ℝ) : ℂ) + t * I
    have hsre : s.re = -(A : ℝ) := by simp [s]
    have hsim : s.im = t := by simp [s]
    have hXs : ‖(X : ℂ) ^ s‖ = N ^ (-(A : ℝ)) * (x : ℝ) ^ (-(A : ℝ)) := by
      rw [norm_cpow_eq_rpow_re_of_pos hX, hsre, hXdef, Real.mul_rpow hN.le hxR.le]
    have hxi : ‖(x : ℂ)⁻¹‖ = (x : ℝ) ^ (-(1 : ℝ)) := by
      rw [norm_inv, Complex.norm_natCast, Real.rpow_neg_one]
    have hH := norm_H0_le_one M χs u (s := s) (by rw [hsre]; linarith)
    have hq : ‖(q : ℂ) ^ (1 - 2 * s)‖ ≤ (q : ℝ) ^ (1 + 2 * A) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp [s])
    have hg := hγ s u (by rw [hsre]) (by rw [hsre]; linarith)
    have hL := norm_LFunctionTrivChar_two_le M (w := 1 - s) (by simp [s])
    have hwt := hw (-(A : ℝ)) t (by rw [abs_neg, abs_of_nonneg (by positivity)])
    have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hwt' : ‖gwM s‖ * (1 + |t|) ^ (1 + 2 * A) ≤ Cw * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
      rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc ‖gwM s‖ * (1 + |t|) ^ (1 + 2 * A) * (1 + |t|) ^ 2 = ‖gwM s‖ * (1 + |t|) ^ (1 + 2 * A + 2) := by
            ring
        _ ≤ Cw := hwt
    have hxx : (x : ℝ) ^ (-(A : ℝ)) * (x : ℝ) ^ (-(1 : ℝ)) = (x : ℝ) ^ (-(1 + A : ℝ)) := by
      rw [← Real.rpow_add hxR]; ring_nf
    simp only [hZdef, norm_mul]
    rw [hXs, hxi, hsim] at *
    calc ‖gwM s‖ * (N ^ (-(A : ℝ)) * (x : ℝ) ^ (-(A : ℝ))) *
          ((x : ℝ) ^ (-(1 : ℝ)) * ‖H0 M χs u s‖ * (‖(q : ℂ) ^ (1 - 2 * s)‖ * ‖gammaFac (1 - s) u‖) *
            ‖L₀ (2 * (1 - s))‖)
        ≤ ‖gwM s‖ * (N ^ (-(A : ℝ)) * (x : ℝ) ^ (-(A : ℝ))) *
          ((x : ℝ) ^ (-(1 : ℝ)) * 4 ^ #M.primeFactors * ((q : ℝ) ^ (1 + 2 * A) *
            (Cγ * (1 + |u|) ^ (1 + 2 * A) * (1 + |t|) ^ (1 + 2 * A))) * zeta2) := by
          gcongr
      _ = B * (‖gwM s‖ * (1 + |t|) ^ (1 + 2 * A)) := by
          simp only [B]; rw [← hxx]; ring
      _ ≤ B * (Cw * (1 + ‖t‖) ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left hwt' hB
      _ = B * Cw * (1 + ‖t‖) ^ (-(2 : ℝ)) := by ring
  · rw [integral_const_mul]
    simp only [B]
    apply le_of_eq
    ring

end Young.Hybrid
