/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainDBil
import Young.Hybrid.MainReduce

/-!
# Glueing the per-`g` bounds of the main term (blueprint, Section 5.5)

A bilinear form whose weight depends only on the gcd coordinates is reduced, via
`sum_pairs_reduced`, to forms in the reduced coefficients `A^{g,e}`; a uniform bound for those
gives a bound for the original form, with the multiplicity `N^ε` of `sum_gcd_mult_le`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- **Glueing.** A bound `F ‖A^{g,e}‖²` for every reduced form gives `F C N^ε ‖α‖²`. -/
theorem exists_glue_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) (F : ℝ), 0 ≤ N → 0 ≤ F →
    (∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ,
      ‖∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            R (g₁ * g₂) (u.1 * v.2) (v.1 * u.2)‖ ≤
        F * ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) →
    ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
      F * (C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
  obtain ⟨C, hC, hmult⟩ := sum_gcd_mult_le hε
  refine ⟨C, hC, fun N α R F hN hF h ↦ ?_⟩
  rw [sum_pairs_reduced]
  have hμ : ∀ e : ℕ, ‖(μ e : ℂ)‖ ≤ 1 := fun e ↦ by
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  calc _ ≤ ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
          F * ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun g₁ hg₁ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun g₂ hg₂ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun e₁ _ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun e₂ _ ↦ ?_)
        have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
        have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
        rw [norm_mul, norm_mul, ← sum_norm_redCoeff_sq α hg₁0 hg₂0 e₁ e₂]
        calc ‖(μ e₁ : ℂ)‖ * ‖(μ e₂ : ℂ)‖ * _ ≤ 1 * 1 * (F * ∑ u ∈ pairs (N / (g₁ * g₂)),
              ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) := by
              gcongr
              · exact hμ e₁
              · exact hμ e₂
              · exact h g₁ hg₁ g₂ hg₂ e₁ e₂
          _ = _ := by ring
    _ ≤ F * (C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hmult N α hN) hF

open scoped Classical in
/-- **The `𝒟` sum in the original coordinates**:
`|Σ_{x,y} α_x \bar α_y R_𝒟(g; m₁, m₂)| ≪ B_w (YkN)^{10ε} N^ε (D₀/Y) ‖α‖²`. -/
theorem exists_D_total_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k : ℕ), 1 ≤ Y → 1 ≤ k →
    ∀ (N : ℝ) (α : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc : ℝ), 1 ≤ N → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
      C * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hD⟩ := exists_D_form_le hε hε1
  obtain ⟨Cg, hCg, hglue⟩ := exists_glue_le hε
  refine ⟨C₁ * Cg, by positivity, ?_⟩
  intro w T Bw hT hB Y k hY hk N α B D₀ Kc hN hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  set F : ℝ := C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) with hF
  have hF0 : 0 ≤ F := by
    have : (0 : ℝ) ≤ Y * k * N := by positivity
    positivity
  have h := hglue N α (RD w T Y k B) F (by linarith) hF0 fun g₁ hg₁ g₂ hg₂ e₁ e₂ ↦ by
    have hg₁1 : 1 ≤ g₁ := (mem_Icc.1 hg₁).1
    have hg₂1 : 1 ≤ g₂ := (mem_Icc.1 hg₂).1
    have hg1 : 1 ≤ g₁ * g₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg' : (1 : ℝ) ≤ ((g₁ * g₂ : ℕ) : ℝ) := by exact_mod_cast hg1
    have hgpos : (0 : ℝ) < (g₁ : ℝ) * g₂ := by positivity
    by_cases hN' : 1 ≤ N / (g₁ * g₂)
    swap
    · have hempty : pairs (N / (g₁ * g₂)) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu ↦ hN' ?_
        obtain ⟨-, -, -, -, h2⟩ := mem_pairs_iff.1 hu
        have : (1 : ℝ) ≤ ((u.1 * u.2 : ℕ) : ℝ) := by
          obtain ⟨⟨a, -⟩, ⟨b, -⟩, -⟩ := mem_pairs_iff.1 hu
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
        linarith
      simp [hempty]
    have hb := hD w T Bw hT hB Y k (g₁ * g₂) hY hk hg1 (N / (g₁ * g₂)) (redCoeff N α g₁ g₂ e₁ e₂)
      B D₀ Kc hN' hYB hD₀ hKc fun X R U ℓ h1 h2 h3 h4 h5 h6 ↦ by
        have := hΔ X R U ((g₁ * g₂ : ℕ) : ℝ) ℓ h1 h2 h3 hg' h4 h6 h5
        push_cast at this ⊢
        exact this
    have e : Y * ((k : ℝ)) * ((g₁ * g₂ : ℕ) : ℝ) * (N / (g₁ * g₂)) = Y * k * N := by
      push_cast; field_simp
    rw [e] at hb
    simpa [hF] using hb
  refine h.trans (le_of_eq ?_)
  rw [hF]; ring

end Young.Hybrid
