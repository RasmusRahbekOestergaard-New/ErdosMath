/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Lemma54

/-!
# Lemma 5.4 with two sizes

In the blueprint the two sides of the bilinear forms have sizes `M₁ = a₁′b₁′` and `M₂ = a₂′b₂′`,
which need not be equal. The proof of `lemma54` goes through unchanged: detect
`(a₁b₁, a₂b₂) = 1` by Möbius over `e ≤ max(M₁, M₂)` and use `|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`.

`lemma54_two`: if `Δ_Θ(Q, k, T, M₁) ≤ D₁` and `Δ_Θ(Q, k, T, M₂) ≤ D₂` then
`S_γ ≤ (D₁/2) ∑ τ(ab)|γ⁽¹⁾|² + (D₂/2) ∑ τ(ab)|γ⁽²⁾|²`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid

open scoped Classical in
/-- The bilinear form with the coprimality condition, sides of sizes `M₁` and `M₂`. -/
noncomputable def bilin2 (M₁ M₂ : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs M₁, ∑ y ∈ pairs M₂,
    if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
    else 0

theorem bilin2_self (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) : bilin2 M M γ₁ γ₂ L = bilin M γ₁ γ₂ L := rfl

/-- Möbius inversion, with `e ≤ B` for any `B ≥ ⌊M₁⌋`. -/
theorem bilin2_eq {M₁ M₂ : ℝ} {B : ℕ} (hB : ⌊M₁⌋₊ ≤ B) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    bilin2 M₁ M₂ γ₁ γ₂ L = ∑ e ∈ range (B + 1), (μ e : ℂ) *
      ((∑ x ∈ pairs M₁, divCoeff e γ₁ x * L x) *
        ∑ y ∈ pairs M₂, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)) := by
  classical
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  unfold bilin2
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  calc (if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
        else 0)
      = (∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ x.1 * x.2 then 1 else 0) *
          (if e ∣ y.1 * y.2 then 1 else 0))) *
          (γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))) := by
        rw [coprime_indicator hm1 (hmB.trans hB)]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun e _ ↦ ?_
        unfold divCoeff
        split_ifs <;> ring

theorem norm_bilin2_le {M₁ M₂ : ℝ} {B : ℕ} (hB : ⌊M₁⌋₊ ≤ B) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    ‖bilin2 M₁ M₂ γ₁ γ₂ L‖ ≤ ∑ e ∈ range (B + 1),
      (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * L x‖ ^ 2 +
        ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ ^ 2) / 2 := by
  rw [bilin2_eq hB]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
  set A := ∑ x ∈ pairs M₁, divCoeff e γ₁ x * L x
  have hB' : ‖∑ y ∈ pairs M₂, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)‖ =
      ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_conj, divCoeff_conj]
  have hμ : ‖(μ e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  rw [norm_mul, norm_mul, hB']
  set u := ‖A‖
  set v := ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have h2 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
  calc ‖(μ e : ℂ)‖ * (u * v) ≤ 1 * (u * v) :=
        mul_le_mul_of_nonneg_right hμ (mul_nonneg hu hv)
    _ ≤ _ := by rw [one_mul]; exact h2

open scoped Classical in
/-- The integrand of `S_γ` with two sizes. -/
noncomputable def bilinG2 (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (M₁ M₂ : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ)
    (t : ℝ) : ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖bilin2 M₁ M₂ γ₁ γ₂ (lamΘ Θ χ θ t)‖

/-- `S_γ(Q, k, T; M₁, M₂)`. -/
noncomputable def bilinSum2 (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T M₁ M₂ : ℝ)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, bilinG2 Θ Q k M₁ M₂ γ₁ γ₂ t

variable {Θ : ThetaSel}

theorem bilinG2_le (Q : ℝ) (k : ℕ) {M₁ M₂ : ℝ} {B : ℕ} (hB : ⌊M₁⌋₊ ≤ B)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    bilinG2 Θ Q k M₁ M₂ γ₁ γ₂ t ≤ ∑ e ∈ range (B + 1),
      (famG Θ Q k M₁ (divCoeff e γ₁) t +
        famG Θ Q k M₂ (divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y))) t) / 2 := by
  classical
  unfold bilinG2 famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ θ : DirichletCharacter ℂ k, ∑ e ∈ range (B + 1),
          (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 :=
        sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ norm_bilin2_le hB _ _ _
    _ = ∑ e ∈ range (B + 1), ∑ q ∈ moduli Q k,
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 := by
        exact (sum_congr rfl fun q _ ↦ (sum_congr rfl fun χ _ ↦ sum_comm).trans sum_comm).trans
          sum_comm
    _ = _ := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun χ _ ↦ ?_
        rw [← sum_add_distrib, sum_div]

/-- `∑_{e ≤ B} ∑ |γ e-part|² = ∑ τ(ab)|γ|²` for any `B ≥ ⌊M⌋`. -/
theorem sum_norm_divCoeff_eq' {M : ℝ} {B : ℕ} (hB : ⌊M⌋₊ ≤ B) (γ : ℕ × ℕ → ℂ) :
    ∑ e ∈ range (B + 1), ∑ x ∈ pairs M, ‖divCoeff e γ x‖ ^ 2 =
      ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * ‖γ x‖ ^ 2 := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  have hs : (range (B + 1)).filter (fun e ↦ e ∣ x.1 * x.2) = (x.1 * x.2).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have := Nat.le_of_dvd (by omega) h
      exact ⟨by omega, h⟩
  calc ∑ e ∈ range (B + 1), ‖divCoeff e γ x‖ ^ 2
      = ∑ e ∈ range (B + 1), if e ∣ x.1 * x.2 then ‖γ x‖ ^ 2 else 0 :=
        sum_congr rfl fun e _ ↦ by unfold divCoeff; split_ifs <;> simp
    _ = _ := by rw [← sum_filter, hs, sum_const, nsmul_eq_mul]

/-- **Lemma 5.4 with two sizes.** -/
theorem lemma54_two {Q T M₁ M₂ D₁ D₂ : ℝ} {k : ℕ} (h₁ : YoungBound Θ Q k T M₁ D₁)
    (h₂ : YoungBound Θ Q k T M₂ D₂) (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum2 Θ Q k T M₁ M₂ γ₁ γ₂ ≤
      D₁ / 2 * ∑ x ∈ pairs M₁, (#(x.1 * x.2).divisors : ℝ) * ‖γ₁ x‖ ^ 2 +
        D₂ / 2 * ∑ x ∈ pairs M₂, (#(x.1 * x.2).divisors : ℝ) * ‖γ₂ x‖ ^ 2 := by
  set B := max ⌊M₁⌋₊ ⌊M₂⌋₊
  have hB₁ : ⌊M₁⌋₊ ≤ B := le_max_left _ _
  have hB₂ : ⌊M₂⌋₊ ≤ B := le_max_right _ _
  set γ₂' : ℕ × ℕ → ℂ := fun y ↦ (starRingEnd ℂ) (γ₂ y)
  have hI : ∀ (M : ℝ) (β : ℕ × ℕ → ℂ),
      Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
    fun M β ↦ integrableOn_dyadic (continuous_famG _ _ _ β) T
  have hJ : ∀ e, Integrable (fun t ↦ (famG Θ Q k M₁ (divCoeff e γ₁) t +
      famG Θ Q k M₂ (divCoeff e γ₂') t) / 2) (volume.restrict (dyadic T)) :=
    fun e ↦ ((hI _ _).add (hI _ _)).div_const 2
  have step1 : bilinSum2 Θ Q k T M₁ M₂ γ₁ γ₂ ≤ ∑ e ∈ range (B + 1),
      (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 := by
    unfold bilinSum2
    have e1 : ∑ e ∈ range (B + 1),
        (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 =
        ∫ t in dyadic T, ∑ e ∈ range (B + 1),
          (famG Θ Q k M₁ (divCoeff e γ₁) t + famG Θ Q k M₂ (divCoeff e γ₂') t) / 2 := by
      rw [integral_finsetSum _ fun e _ ↦ hJ e]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [integral_div, integral_add (hI _ _) (hI _ _)]
      rfl
    rw [e1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ ?_)
      (integrable_finsetSum _ fun e _ ↦ hJ e) (Filter.Eventually.of_forall fun t ↦ ?_)
    · unfold bilinG2; positivity
    · exact bilinG2_le Q k hB₁ γ₁ γ₂ t
  have hn : ∀ x, ‖γ₂' x‖ = ‖γ₂ x‖ := fun x ↦ Complex.norm_conj _
  have step2 : ∑ e ∈ range (B + 1),
      (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 ≤
      ∑ e ∈ range (B + 1), (D₁ / 2 * ∑ x ∈ pairs M₁, ‖divCoeff e γ₁ x‖ ^ 2 +
        D₂ / 2 * ∑ x ∈ pairs M₂, ‖divCoeff e γ₂' x‖ ^ 2) := by
    refine sum_le_sum fun e _ ↦ ?_
    have := add_le_add (h₁ (divCoeff e γ₁)) (h₂ (divCoeff e γ₂'))
    linarith
  refine step1.trans (step2.trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_norm_divCoeff_eq' hB₁,
    sum_norm_divCoeff_eq' hB₂]
  simp_rw [hn]

end Young.Hybrid
