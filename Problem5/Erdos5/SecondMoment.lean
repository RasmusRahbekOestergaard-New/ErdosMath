import Erdos5.Averages

/-!
# The second moment of `d / φ(d)`

`∑_{d ≤ D} (d / φ(d))² ≤ 729 D`, by the same induction as for the first moment.
-/

open Finset

namespace Erdos5

/-- If `w p / p ≤ c / (p (p - 1))` then `∑_{d ≤ D} ∏_{p ∣ d} (1 + w p) ≤ e^c D`. -/
theorem sum_prod_primeFactors_one_add_le (w : ℕ → ℝ) (c : ℝ) (hw : ∀ n, 0 ≤ w n)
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

/-- The second moment of `∏_{p ∣ d} (1 - 1/p)⁻¹ = d / φ(d)` over `d ≤ D` is at most `729 D`. -/
theorem sum_sq_prod_primeFactors_inv_le (D : ℕ) :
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

end Erdos5
