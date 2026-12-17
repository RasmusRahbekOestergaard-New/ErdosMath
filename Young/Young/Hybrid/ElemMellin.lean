/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.GaussShift
import Young.Hybrid.LFunGrowth

/-!
# The sum over `g` on the elementary side (Theorem 1.5, stage D)

For `m ≥ 1`, `X > 0` and `0 < ε < 1/2`:
`Σ_{g ≥ 1, (g, m) = 1} w(g²/X) = w̃(1/2) X^{1/2} ∏_{p | m}(1 - 1/p) / 2
  + (1/2π) ∫ w̃(ε + it) X^{ε+it} L(2(ε + it), χ₀) dt` (`gsum_mellin`),

with `χ₀` the trivial character mod `m`, so `L(2s, χ₀) = ζ(2s) ∏_{p | m}(1 - p^{-2s})`.
Mellin inversion (`lgw_sum_inversion`) on `Re s = 1`, then `gauss_shift` past the pole at
`s = 1/2`, using that `(s - 1) L(s, χ₀)` is entire (`LFunctionTrivChar₁`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- The indicator `1[(n + 1, m) = 1]`. -/
noncomputable def copInd (m : ℕ) (n : ℕ) : ℂ := if Nat.Coprime (n + 1) m then 1 else 0

theorem norm_copInd_le (m n : ℕ) : ‖copInd m n‖ ≤ 1 := by
  unfold copInd; split_ifs <;> simp

theorem sq_cpow_eq (n : ℕ) (w : ℂ) :
    ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) = 1 / ((n + 1 : ℕ) : ℂ) ^ (2 * w) := by
  have e1 : ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [e1, natCast_mul_natCast_cpow, show (2 : ℂ) * w = ((2 : ℕ) : ℂ) * w by norm_num,
    cpow_nat_mul, cpow_neg, one_div]
  ring

/-- The Dirichlet series of `copInd` at `2w` is `L(2w, χ₀)`. -/
theorem tsum_copInd (m : ℕ) [NeZero m] {w : ℂ} (hw : 1 / 2 < w.re) :
    ∑' n : ℕ, copInd m n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) =
      DirichletCharacter.LFunctionTrivChar m (2 * w) := by
  have h2 : 1 < (2 * w).re := by simp; linarith
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ h2,
    LSeries]
  have hs : LSeriesSummable (fun n ↦ (1 : DirichletCharacter ℂ m) n) (2 * w) :=
    ZMod.LSeriesSummable_of_one_lt_re _ h2
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), sq_cpow_eq, copInd]
  by_cases h : Nat.Coprime (n + 1) m
  · have hu : IsUnit (((n + 1 : ℕ) : ZMod m)) := (ZMod.isUnit_iff_coprime _ _).2 h
    rw [if_pos h, MulChar.one_apply hu]; push_cast; ring
  · have hu : ¬ IsUnit (((n + 1 : ℕ) : ZMod m)) := fun hu ↦ h ((ZMod.isUnit_iff_coprime _ _).1 hu)
    rw [if_neg h, MulChar.map_nonunit _ hu]; push_cast; ring

/-- **The `g`-sum on the elementary side.** -/
theorem gsum_mellin (m : ℕ) [NeZero m] {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    ∑' n : ℕ, copInd m n * (lgw ((((n + 1 : ℕ) : ℝ) ^ 2) / X) : ℂ) =
      gwM ((1 / 2 : ℝ) : ℂ) * (X : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (∏ p ∈ m.primeFactors, (1 - (p : ℂ)⁻¹)) / 2 +
        1 / (2 * Real.pi) * ∫ t : ℝ, gwM (ε + t * I) * (X : ℂ) ^ (ε + t * I) *
          DirichletCharacter.LFunctionTrivChar m (2 * (ε + t * I)) := by
  -- Mellin inversion on `Re s = 1`
  have hsum : Summable fun n : ℕ ↦ ‖copInd m n‖ * (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ)) := by
    have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(1 : ℝ)) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show (-2 : ℝ) < -1 by norm_num))
      refine this.congr fun n ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast; ring_nf
    refine hb.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    exact mul_le_of_le_one_left (by positivity) (norm_copInd_le m n)
  have hinv := lgw_sum_inversion (copInd m) (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2))
    (fun n ↦ by positivity) hX hsum
  rw [hinv]
  have hline : ∀ t : ℝ, ∑' n : ℕ, copInd m n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
      (-(((1 : ℝ) : ℂ) + t * I)) = DirichletCharacter.LFunctionTrivChar m (2 * ((1 : ℝ) + t * I)) :=
    fun t ↦ tsum_copInd m (by simp; norm_num)
  simp_rw [hline]
  -- the contour shift
  set L₁ := DirichletCharacter.LFunctionTrivChar₁ m with hL₁
  have hL₁d : Differentiable ℂ L₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ m
  have hZ : ∀ s ∈ (Set.univ : Set ℂ), s ≠ ((1 / 2 : ℝ) : ℂ) →
      DirichletCharacter.LFunctionTrivChar m (2 * s) =
        (s - ((1 / 2 : ℝ) : ℂ))⁻¹ * (L₁ (2 * s) / 2) + 0 := by
    intro s _ hs
    have h2 : 2 * s ≠ 1 := fun h ↦ hs (by push_cast; linear_combination h / 2)
    have hs' : s - ((1 / 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hs
    rw [hL₁]; dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne h2, add_zero]
    field_simp
    push_cast
    ring
  obtain ⟨C, hC, hCb⟩ := LFunctionTrivChar_growth m
  have hbound : ∀ s : ℂ, ε ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
      ‖DirichletCharacter.LFunctionTrivChar m (2 * s)‖ ≤ (C * 10) * (1 + |s.im|) ^ 2 := by
    intro s h1 h2 h3
    have hre : -1 / 2 ≤ (2 * s).re := by simp; linarith
    have hne : 2 * s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; rw [this] at h3; simp at h3; linarith
    have hn : ‖2 * s‖ ≤ 2 * (1 + |s.im|) := by
      rw [norm_mul, Complex.norm_two]
      have := Complex.norm_le_abs_re_add_abs_im s
      have : |s.re| ≤ 1 := abs_le.2 ⟨by linarith, h2⟩
      linarith
    have hinv : ‖2 * s - 1‖⁻¹ ≤ 1 := by
      have : 1 ≤ ‖2 * s - 1‖ := by
        have := Complex.abs_im_le_norm (2 * s - 1)
        simp at this; nlinarith [abs_nonneg s.im]
      exact inv_le_one_of_one_le₀ this
    refine (hCb (2 * s) hre hne).trans ?_
    have hy : 0 ≤ |s.im| := abs_nonneg _
    have : (1 + ‖2 * s‖) ^ 2 + ‖2 * s - 1‖⁻¹ ≤ 10 * (1 + |s.im|) ^ 2 := by
      have h0 : 0 ≤ ‖2 * s‖ := norm_nonneg _
      nlinarith
    calc C * ((1 + ‖2 * s‖) ^ 2 + ‖2 * s - 1‖⁻¹) ≤ C * (10 * (1 + |s.im|) ^ 2) :=
          mul_le_mul_of_nonneg_left this hC
      _ = C * 10 * (1 + |s.im|) ^ 2 := by ring
  have hshift := gauss_shift (X := X) (σ₀ := ε) (σ₁ := 1) (s₀ := 1 / 2) hX (by linarith)
    (by norm_num) isOpen_univ (Set.subset_univ _) hZ
    ((hL₁d.comp (differentiable_id.const_mul 2)).div_const 2).differentiableOn
    (differentiableOn_const 0) hbound
  rw [hshift]
  have hres : L₁ (2 * ((1 / 2 : ℝ) : ℂ)) = ∏ p ∈ m.primeFactors, (1 - (p : ℂ)⁻¹) := by
    rw [hL₁, show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_self]
  rw [hres]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  congr 1; congr 1; ext t; ring_nf

end Young.Hybrid
