/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyCount
import Young.Hybrid.SInftyLine
import Young.Hybrid.MellinDecay
import Young.Hybrid.SmoothCount
import Young.Hybrid.Divisor

/-!
# The total shifted term `O₊'` (blueprint, Prop. 5.5 Step 9)

Summing the bound of `SInftyCount` over the gcd parameters `(g₁, g₂, e₁, e₂)` bounds `H_∞(y)`, and
the rapid decay of `Φ(y)` bounds `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `|Φ(y)| (1 + |y|)^n ≤ K` for every `n`. -/
theorem norm_phiLine_le_pow (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ K, ∀ y : ℝ, ‖phiLine w ε y‖ * (1 + |y|) ^ n ≤ K := by
  obtain ⟨KM, hKM⟩ := norm_mellinW_le_pow w hε (n + 1)
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  set Z := (1 - ε)⁻¹ + 1 + 1 / ε
  refine ⟨KM * Z * max C 0, fun y ↦ ?_⟩
  set s : ℂ := ε + y * I
  have hsre : s.re = ε := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hM := hKM s (by rw [hsre]) (by rw [hsre]; linarith)
  rw [hsim] at hM
  have hE : ‖eProd s‖ ≤ max C 0 := (hC s (by rw [hsre])).trans (le_max_left _ _)
  have hζ : ‖riemannZeta s‖ ≤ Z * (1 + |y|) := by
    have h := norm_riemannZeta_le hε (s := s) (by rw [hsre]) (line_ne_one hε1 y)
    have h1 : 1 - ε ≤ ‖s - 1‖ := by
      have := abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re, abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖s - 1‖⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : ‖s‖ ≤ 1 + |y| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_pos hε] at this; linarith
    have hy : 0 ≤ |y| := abs_nonneg y
    have hZ1 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := h
      _ ≤ (1 - ε)⁻¹ + 1 + (1 + |y|) / ε := by gcongr
      _ ≤ Z * (1 + |y|) := by
          simp only [Z]
          rw [add_mul, add_mul, div_eq_mul_inv, one_div]
          nlinarith [mul_nonneg hZ1 hy, inv_nonneg.2 hε.le]
  have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
  calc ‖phiLine w ε y‖ * (1 + |y|) ^ n
      = ‖mellinW w s‖ * ‖riemannZeta s‖ * ‖eProd s‖ * (1 + |y|) ^ n := by
        simp only [phiLine, norm_mul, s]
    _ ≤ ‖mellinW w s‖ * (Z * (1 + |y|)) * max C 0 * (1 + |y|) ^ n := by gcongr
    _ = (‖mellinW w s‖ * (1 + |y|) ^ (n + 1)) * Z * max C 0 := by ring
    _ ≤ KM * Z * max C 0 := by gcongr

/-- `∫ |Φ(y)| (1 + |ε + iy|)^4 dy < ∞`. -/
theorem integrable_phiLine_weight (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Integrable fun y : ℝ ↦ ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 := by
  obtain ⟨K, hK⟩ := norm_phiLine_le_pow w hε hε1 6
  have hc : Continuous fun y : ℝ ↦ ((‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    exact (continuous_phiLine w hε hε1).norm.mul ((continuous_const.add (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).norm).pow 4)
  have h := integrable_of_decay hc (K := 16 * K) (p := 2) le_rfl fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : 1 + ‖(ε : ℂ) + y * I‖ ≤ 2 * (1 + |y|) := by
      have := Complex.norm_le_abs_re_add_abs_im ((ε : ℂ) + y * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at this
      rw [abs_of_pos hε] at this
      linarith [abs_nonneg y]
    have h1 : (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ 16 * (1 + |y|) ^ 4 := by
      calc (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ (2 * (1 + |y|)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hs 4
        _ = 16 * (1 + |y|) ^ 4 := by ring
    have h2 := hK y
    calc ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 * (1 + |y|) ^ 2
        ≤ ‖phiLine w ε y‖ * (16 * (1 + |y|) ^ 4) * (1 + |y|) ^ 2 := by gcongr
      _ = 16 * (‖phiLine w ε y‖ * (1 + |y|) ^ 6) := by ring
      _ ≤ 16 * K := by gcongr
  have := h.norm
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem boxSupp_redCoeff {N : ℝ} {α : ℕ × ℕ → ℂ} {N₁ N₂ : ℝ} (hα : BoxSupp α N₁ N₂)
    {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (e₁ e₂ : ℕ) :
    BoxSupp (redCoeff N α g₁ g₂ e₁ e₂) (N₁ / g₁) (N₂ / g₂) := by
  intro u hu
  unfold redCoeff at hu
  split_ifs at hu with h
  swap
  · exact absurd rfl hu
  obtain ⟨a1, a2, b1, b2⟩ := hα _ hu
  simp only [liftPair] at a1 a2 b1 b2
  push_cast at a1 a2 b1 b2
  have hg₁' : (0 : ℝ) < g₁ := by positivity
  have hg₂' : (0 : ℝ) < g₂ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hg₁']; linarith
  · rw [mul_div_assoc', lt_div_iff₀ hg₁']; linarith
  · rw [div_le_iff₀ hg₂']; linarith
  · rw [mul_div_assoc', lt_div_iff₀ hg₂']; linarith

open scoped Classical in
theorem sum_norm_redCoeff_sq {N : ℝ} (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (e₁ e₂ : ℕ) :
    ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 =
      ∑ x ∈ pairs N, if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0 := by
  have h := sum_pairs_div_eq (N := N) (e₁ := e₁) (e₂ := e₂) hg₁ hg₂ (fun x ↦ ((‖α x‖ ^ 2 : ℝ) : ℂ))
  have e1 : ∀ u, ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 =
      if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then ‖α (liftPair g₁ g₂ u)‖ ^ 2 else 0 := by
    intro u; unfold redCoeff; split_ifs <;> simp
  simp_rw [e1]
  have h2 : (((∑ u ∈ pairs (N / (g₁ * g₂)), if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then
      ‖α (liftPair g₁ g₂ u)‖ ^ 2 else 0 : ℝ)) : ℂ) =
      (((∑ x ∈ pairs N, if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0 : ℝ)) : ℂ) := by
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    exact h.symm
  exact_mod_cast h2

end Young.Hybrid
