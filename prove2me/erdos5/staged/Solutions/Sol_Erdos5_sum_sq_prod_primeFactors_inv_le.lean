import Mathlib
import Theorems.Thm_Erdos5_sum_prod_primeFactors_one_add_le

open Finset
open Erdos5
theorem solution (D : ℕ) :
    ∑ d ∈ Icc 1 D, (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ 729 * D := by
  set v : ℕ → ℝ := fun p => 1 / ((p - 1 : ℕ) : ℝ) with hv
  set w : ℕ → ℝ := fun p => 2 * v p + v p ^ 2 with hw
  have hvnn : ∀ p : ℕ, 0 ≤ v p := fun p => by simp only [hv]; positivity
  have hwnn : ∀ p : ℕ, 0 ≤ w p := fun p => by have := hvnn p; simp only [hw]; positivity
  have hv1 : ∀ p : ℕ, 1 ≤ p → v p = 1 / ((p : ℝ) - 1) := fun p hp => by
    simp only [hv]; rw [Nat.cast_pred hp]
  have hwc : ∀ n : ℕ, w n / n ≤ 6 * (1 / ((n : ℝ) * (n - 1))) := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [hw, hv]
    · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hvle : v n ≤ 1 := by
        rw [hv1 n (by omega), div_le_one (by linarith)]; linarith
      have hvn := hvnn n
      have hveq : 1 / ((n : ℝ) * (n - 1)) = v n / n := by
        rw [hv1 n (by omega), div_div, mul_comm]
      rw [hveq, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      simp only [hw]
      nlinarith
  have h := sum_prod_primeFactors_one_add_le w 6 hwnn hwc (by norm_num) D
  have hlhs : ∑ d ∈ Icc 1 D, (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 =
      ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 + w p) := by
    refine sum_congr rfl fun d _ => ?_
    rw [← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [hw]
    rw [hv1 p (Nat.prime_of_mem_primeFactors hp).pos]
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have he : Real.exp 6 ≤ 729 := by
    have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [h1]
    calc Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 6
      _ = 729 := by norm_num
  rw [hlhs]
  exact h.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
