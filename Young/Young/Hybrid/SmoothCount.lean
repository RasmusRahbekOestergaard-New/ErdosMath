/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Divisor

/-!
# Counting smooth numbers: `#{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε`

`card_smooth_le_rpow`: for every `ε > 0` there is `C` with
`#{1 ≤ n ≤ X : every prime factor of n divides m} ≤ C X^ε m^ε`.

This is Rankin's trick: the count is at most `∑ (X/n)^ε ≤ X^ε ∏_{p ∣ m} (1 - p^{-ε})⁻¹`
(Mathlib's Euler product over `factoredNumbers`), and a local factor is at most `p^ε` when
`p^ε ≥ 2` and at most `(1 - 2^{-ε})⁻¹ p^ε` otherwise; there are at most `2^{1/ε} + 1` primes of
the second kind.

In the blueprint this bounds the multiplicity of the gcd parametrization (the paper's (5.18)
holds with a factor `N^ε`) and the number of `r₀ ∣ (kg₁g₂)^∞` and `r_g ∣ (g₁g₂)^∞`.
-/

open Finset Real

namespace Young.Hybrid

/-- `n ↦ n^{-ε}` as a completely multiplicative function. -/
noncomputable def rpowNegHom (ε : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-ε)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)

theorem rpowNegHom_apply (ε : ℝ) (n : ℕ) : rpowNegHom ε n = (n : ℝ) ^ (-ε) := rfl

/-- Rankin's trick: `∑_{n ∈ S} n^{-ε} ≤ ∏_{p ∣ m} (1 - p^{-ε})⁻¹` for any finite set `S` of
positive integers whose prime factors divide `m`. -/
theorem sum_rpow_neg_le_prod {ε : ℝ} (hε : 0 < ε) (m : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ m.primeFactors) :
    ∑ n ∈ S, (n : ℝ) ^ (-ε) ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ := by
  classical
  have hlt : ∀ {p : ℕ}, p.Prime → ‖rpowNegHom ε p‖ < 1 := by
    intro p hp
    rw [rpowNegHom_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hlt m.primeFactors).2
  have hfilt : m.primeFactors.filter Nat.Prime = m.primeFactors :=
    filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rw [hfilt] at H
  have hmem : ∀ n ∈ S, n ∈ Nat.factoredNumbers m.primeFactors := by
    intro n hn
    refine ⟨(hS n hn).1, fun p hp ↦ (hS n hn).2 ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, (hS n hn).1⟩
  have := sum_le_hasSum (S.subtype (· ∈ Nat.factoredNumbers m.primeFactors))
    (fun i _ ↦ by rw [rpowNegHom_apply]; positivity) H
  rw [sum_subtype_of_mem (fun n ↦ rpowNegHom ε n) hmem] at this
  simpa only [rpowNegHom_apply, map_natCast] using this

/-- The local factor: `(1 - p^{-ε})⁻¹ ≤ c_p p^ε` with `c_p = 1` when `p^ε ≥ 2`. -/
theorem inv_one_sub_rpow_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else (1 - (2 : ℝ) ^ (-ε))⁻¹) * (p : ℝ) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (1 : ℝ) ≤ (p : ℝ) ^ ε := one_le_rpow (by linarith) hε.le
  have hneg : (p : ℝ) ^ (-ε) = ((p : ℝ) ^ ε)⁻¹ := rpow_neg hp0.le ε
  have h2lt : (2 : ℝ) ^ (-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  split_ifs with h
  · rw [one_mul, hneg]
    have hq : 0 < (p : ℝ) ^ ε := by positivity
    have h1 : ((p : ℝ) ^ ε)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    have h3 : 0 < 1 - ((p : ℝ) ^ ε)⁻¹ := by linarith
    rw [inv_le_iff_one_le_mul₀' h3]
    have : (1 - ((p : ℝ) ^ ε)⁻¹) * (p : ℝ) ^ ε = (p : ℝ) ^ ε - 1 := by
      field_simp
    rw [this]; linarith
  · have h3 : 0 < 1 - (2 : ℝ) ^ (-ε) := by linarith
    have hle : (p : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ (-ε) :=
      rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have h4 : 0 < 1 - (p : ℝ) ^ (-ε) := by linarith
    calc (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
          inv_anti₀ h3 (by linarith)
      _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * (p : ℝ) ^ ε :=
          le_mul_of_one_le_right (by positivity) hpe

/-- `∏_{p ∣ m} (1 - p^{-ε})⁻¹ ≪_ε m^ε`. -/
theorem prod_inv_one_sub_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m ≠ 0 →
      ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ C * (m : ℝ) ^ ε := by
  set c : ℝ := (1 - (2 : ℝ) ^ (-ε))⁻¹ with hc
  have h2lt : (2 : ℝ) ^ (-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hc1 : 1 ≤ c := by
    rw [hc]; exact one_le_inv₀ (by linarith) |>.2 (by linarith)
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ with hB
  refine ⟨c ^ (B + 1), one_le_pow₀ hc1, fun m hm ↦ ?_⟩
  set f : ℕ → ℝ := fun p ↦ if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else c with hf
  have hsmall : m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε) ⊆ range (B + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    push Not at hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := rpow_le_rpow (by positivity) hp.2.le (show 0 ≤ 1 / ε by positivity)
    rwa [← rpow_mul hp0, mul_one_div_cancel hε.ne', rpow_one] at this
  have hprodf : ∏ p ∈ m.primeFactors, f p ≤ c ^ (B + 1) := by
    rw [← prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε)]
    have e1 : ∏ p ∈ m.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p = 1 :=
      prod_eq_one fun p hp ↦ by simp only [hf]; rw [if_pos (mem_filter.1 hp).2]
    have e2 : ∏ p ∈ m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p =
        c ^ #(m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)) := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp ↦ by simp only [hf]; rw [if_neg (mem_filter.1 hp).2]
    rw [e1, e2, one_mul]
    exact pow_le_pow_right₀ hc1 ((card_le_card hsmall).trans (by simp))
  have hrad : ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε ≤ (m : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    refine rpow_le_rpow (by positivity) ?_ hε.le
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  calc ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹
      ≤ ∏ p ∈ m.primeFactors, f p * (p : ℝ) ^ ε :=
        prod_le_prod₀ (fun p hp ↦ by
            have := rpow_lt_one_of_one_lt_of_neg
              (show (1 : ℝ) < p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
              (show -ε < 0 by linarith)
            exact (inv_pos.2 (by linarith)).le)
          fun p hp ↦ inv_one_sub_rpow_le hε (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ m.primeFactors, f p) * ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε := prod_mul_distrib
    _ ≤ c ^ (B + 1) * (m : ℝ) ^ ε :=
        mul_le_mul hprodf hrad (prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- **Smooth numbers are sparse**: `#{1 ≤ n ≤ X : n ∣ m^∞} ≪_ε X^ε m^ε`. -/
theorem card_smooth_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : ℝ), m ≠ 0 → 1 ≤ X →
      (#((Icc 1 ⌊X⌋₊).filter fun n ↦ n.primeFactors ⊆ m.primeFactors) : ℝ) ≤
        C * X ^ ε * (m : ℝ) ^ ε := by
  obtain ⟨C, hC, hprod⟩ := prod_inv_one_sub_rpow_le hε
  refine ⟨C, hC, fun m X hm hX ↦ ?_⟩
  set S := (Icc 1 ⌊X⌋₊).filter fun n ↦ n.primeFactors ⊆ m.primeFactors with hSdef
  have hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ m.primeFactors := by
    intro n hn
    rw [hSdef, mem_filter, mem_Icc] at hn
    exact ⟨by omega, hn.2⟩
  have hX0 : 0 < X := by linarith
  have h1 : (#S : ℝ) ≤ ∑ n ∈ S, X ^ ε * (n : ℝ) ^ (-ε) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun n hn ↦ ?_
    rw [hSdef, mem_filter, mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hn.1.2).trans (Nat.floor_le hX0.le)
    rw [rpow_neg (by linarith), ← div_eq_mul_inv, ← div_rpow hX0.le (by linarith)]
    exact one_le_rpow ((one_le_div (by linarith)).2 hnX) hε.le
  rw [← mul_sum] at h1
  calc (#S : ℝ) ≤ X ^ ε * ∑ n ∈ S, (n : ℝ) ^ (-ε) := h1
    _ ≤ X ^ ε * (C * (m : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left ((sum_rpow_neg_le_prod hε m S hS).trans (hprod m hm))
          (by positivity)
    _ = C * X ^ ε * (m : ℝ) ^ ε := by ring

end Young.Hybrid
