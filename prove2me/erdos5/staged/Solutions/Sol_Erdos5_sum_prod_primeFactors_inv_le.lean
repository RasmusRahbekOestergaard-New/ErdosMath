import Mathlib
import Theorems.Thm_Erdos5_sum_prod_one_add_le
import Theorems.Thm_Erdos5_sum_range_inv_mul_pred

open Finset
open Erdos5
theorem solution (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ 3 * D := by
  classical
  set w : ℕ → ℝ := fun p => 1 / ((p - 1 : ℕ) : ℝ) with hw
  have hwnn : ∀ p : ℕ, 0 ≤ w p := fun p => by simp only [hw]; positivity
  have hw1 : ∀ p : ℕ, 1 ≤ p → w p = 1 / ((p : ℝ) - 1) := fun p hp => by
    simp only [hw]; rw [Nat.cast_pred hp]
  have hmain := sum_prod_one_add_le w hwnn (D + 1).primesBelow
    (fun p hp => Nat.prime_of_mem_primesBelow hp) D
  have hlhs : ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ =
      ∑ d ∈ Icc 1 D, ∏ p ∈ (D + 1).primesBelow with p ∣ d, (1 + w p) := by
    refine sum_congr rfl fun d hd => ?_
    rw [mem_Icc] at hd
    have hset : {p ∈ (D + 1).primesBelow | p ∣ d} = d.primeFactors := by
      ext p
      simp only [mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_, hp⟩, hpd⟩; exact ⟨hp, hpd, by omega⟩
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega) hpd).trans hd.2), hp⟩, hpd⟩
    rw [hset]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [hw1 p (Nat.prime_of_mem_primeFactors hp).pos]
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hprod : ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) ≤ 3 := by
    calc ∏ p ∈ (D + 1).primesBelow, (1 + w p / p)
        ≤ ∏ p ∈ (D + 1).primesBelow, Real.exp (w p / p) :=
          prod_le_prod (fun p _ => by have := hwnn p; positivity)
            fun p _ => by linarith [Real.add_one_le_exp (w p / p)]
      _ = Real.exp (∑ p ∈ (D + 1).primesBelow, w p / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          have hterm : ∀ n : ℕ, w n / n = 1 / ((n : ℝ) * (n - 1)) := fun n => by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · rw [hw1 n hn, div_div, mul_comm]
          have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) * (n - 1)) := fun n => by
            rw [← hterm]; have := hwnn n; positivity
          simp_rw [hterm]
          calc ∑ p ∈ (D + 1).primesBelow, 1 / ((p : ℝ) * (p - 1))
              ≤ ∑ n ∈ range (D + 1), 1 / ((n : ℝ) * (n - 1)) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => hnn n
            _ ≤ 1 := by
                rcases Nat.eq_zero_or_pos D with rfl | hD
                · simp
                · rw [sum_range_inv_mul_pred D hD]
                  have : (0 : ℝ) ≤ 1 / D := by positivity
                  linarith
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [hlhs]
  calc _ ≤ (D : ℝ) * ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) := hmain
    _ ≤ D * 3 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = 3 * D := mul_comm _ _
