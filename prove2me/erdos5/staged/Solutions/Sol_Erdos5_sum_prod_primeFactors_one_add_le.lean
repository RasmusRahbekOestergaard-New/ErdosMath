import Mathlib
import Theorems.Thm_Erdos5_sum_prod_one_add_le
import Theorems.Thm_Erdos5_sum_range_inv_mul_pred

open Finset
open Erdos5
theorem solution (w : ℕ → ℝ) (c : ℝ) (hw : ∀ n, 0 ≤ w n)
    (hwc : ∀ n : ℕ, w n / n ≤ c * (1 / ((n : ℝ) * (n - 1)))) (hc : 0 ≤ c) (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 + w p) ≤ Real.exp c * D := by
  classical
  have hmain := sum_prod_one_add_le w hw (D + 1).primesBelow
    (fun p hp => Nat.prime_of_mem_primesBelow hp) D
  have hlhs : ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 + w p) =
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
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) * (n - 1)) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have hprod : ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) ≤ Real.exp c := by
    calc ∏ p ∈ (D + 1).primesBelow, (1 + w p / p)
        ≤ ∏ p ∈ (D + 1).primesBelow, Real.exp (w p / p) :=
          prod_le_prod (fun p _ => by have := hw p; positivity)
            fun p _ => by linarith [Real.add_one_le_exp (w p / p)]
      _ = Real.exp (∑ p ∈ (D + 1).primesBelow, w p / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp c := by
          refine Real.exp_le_exp.2 ?_
          calc ∑ p ∈ (D + 1).primesBelow, w p / p
              ≤ ∑ p ∈ (D + 1).primesBelow, c * (1 / ((p : ℝ) * (p - 1))) :=
                sum_le_sum fun p _ => hwc p
            _ ≤ ∑ n ∈ range (D + 1), c * (1 / ((n : ℝ) * (n - 1))) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
                  mul_nonneg hc (hnn n)
            _ = c * ∑ n ∈ range (D + 1), 1 / ((n : ℝ) * (n - 1)) := by rw [mul_sum]
            _ ≤ c * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ hc
                rcases Nat.eq_zero_or_pos D with rfl | hD
                · simp
                · rw [sum_range_inv_mul_pred D hD]
                  have : (0 : ℝ) ≤ 1 / D := by positivity
                  linarith
            _ = c := mul_one c
  rw [hlhs]
  calc _ ≤ (D : ℝ) * ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) := hmain
    _ ≤ D * Real.exp c := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = Real.exp c * D := mul_comm _ _
