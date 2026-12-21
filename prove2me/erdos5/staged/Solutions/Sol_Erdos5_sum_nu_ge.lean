import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve
import Theorems.Thm_Erdos5_prod_mul_sum_inv_le
import Theorems.Thm_Erdos5_card_divisors_coprime_le

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
open Classical
theorem solution (hd0 : d ≠ 0) (V W : ℕ) (hVW : V * V ≤ W) :
    (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤
      ∑ m ∈ Icc 1 W, nu d m := by
  set A := Icc 1 V with hA
  set B := {b ∈ Icc 1 V | ∀ p ∈ d.primeFactors, ¬ p ∣ b} with hB
  have h1 := prod_mul_sum_inv_le d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) V
  have hH : 0 ≤ ∑ a ∈ A, 1 / (a : ℝ) := sum_nonneg fun _ _ => by positivity
  have hmaps : ∀ ab ∈ A ×ˢ B, ab.1 * ab.2 ∈ Icc 1 W := by
    intro ab hab
    simp only [hA, hB, mem_product, mem_Icc, mem_filter] at hab
    rw [mem_Icc]
    exact ⟨Nat.mul_pos hab.1.1 hab.2.1.1, (Nat.mul_le_mul hab.1.2 hab.2.1.2).trans hVW⟩
  calc (∑ a ∈ A, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      = (∑ a ∈ A, 1 / (a : ℝ)) *
        ((∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * ∑ a ∈ A, 1 / (a : ℝ)) := by ring
    _ ≤ (∑ a ∈ A, 1 / (a : ℝ)) * ∑ b ∈ B, 1 / (b : ℝ) := mul_le_mul_of_nonneg_left h1 hH
    _ = ∑ ab ∈ A ×ˢ B, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ = ∑ m ∈ Icc 1 W, ∑ ab ∈ A ×ˢ B with ab.1 * ab.2 = m, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ m ∈ Icc 1 W, nu d m := by
        refine sum_le_sum fun m hm => ?_
        have hm0 : m ≠ 0 := by rw [mem_Icc] at hm; omega
        have hcongr : ∑ ab ∈ A ×ˢ B with ab.1 * ab.2 = m, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) =
            #{ab ∈ A ×ˢ B | ab.1 * ab.2 = m} * (1 / (m : ℝ)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun ab hab => by rw [(mem_filter.1 hab).2]
        have hcard : #{ab ∈ A ×ˢ B | ab.1 * ab.2 = m} ≤
            #{b ∈ m.divisors | ∀ p ∈ d.primeFactors, ¬ p ∣ b} := by
          refine card_le_card_of_injOn (fun ab => ab.2) ?_ ?_
          · intro ab hab
            simp only [hA, hB, coe_filter, mem_product, mem_Icc, mem_filter, Set.mem_ofPred_eq]
              at hab
            simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
            exact ⟨⟨hab.2 ▸ dvd_mul_left _ _, hm0⟩, hab.1.2.2⟩
          · intro ab hab ab' hab' h
            simp only [hA, hB, coe_filter, mem_product, mem_Icc, mem_filter, Set.mem_ofPred_eq]
              at hab hab'
            have h' : ab.2 = ab'.2 := h
            have h2 : ab.1 * ab.2 = ab'.1 * ab.2 := by rw [hab.2, h', hab'.2]
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right hab.1.2.1.1 h2) h'
        rw [hcongr, nu_apply d hm0, div_eq_mul_one_div (rho d m)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (by exact_mod_cast hcard) (card_divisors_coprime_le d hd0 m hm0)
