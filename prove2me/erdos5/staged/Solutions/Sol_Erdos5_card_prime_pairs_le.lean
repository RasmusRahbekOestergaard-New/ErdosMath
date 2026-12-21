import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve
import Theorems.Thm_Erdos5_SieveAux_prime_dvd_primorial_iff
import Theorems.Thm_Erdos5_SieveAux_selbergBoundingSum_ge_sum_div
import Theorems.Thm_Erdos5_abs_card_dvd_sub_le
import Theorems.Thm_Erdos5_rho_of_squarefree
import Theorems.Thm_Erdos5_six_pow_card_primeFactors_le
import Theorems.Thm_Erdos5_card_prime_pairs_le_siftedSum
import Theorems.Thm_Erdos5_sum_nu_ge

section
open Finset

namespace Erdos5

theorem rho_pos (d m : ℕ) : 0 < rho d m := by
  unfold rho
  exact Finset.prod_pos fun p _ => pow_pos (by split_ifs <;> norm_num) _

end Erdos5
end

section
open Finset
open scoped ArithmeticFunction.omega

namespace Erdos5

theorem nu_nonneg (d m : ℕ) : 0 ≤ nu d m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [nu]
  · rw [nu_apply d hm]; exact div_nonneg (rho_pos d m).le (Nat.cast_nonneg _)

theorem mul_add_injective (d : ℕ) : Function.Injective fun n : ℕ => n * (n + d) := by
  have hmono : StrictMono fun n : ℕ => n * (n + d) := fun a b hab =>
    Nat.mul_lt_mul_of_lt_of_le hab (by omega) (by omega)
  exact hmono.injective

variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)

open Classical in
theorem twinSieve_multSum (m : ℕ) :
    BoundingSieve.multSum (s := (twinSieve d x Y hd hY).toBoundingSieve) m =
      #{n ∈ range x | m ∣ n * (n + d)} := by
  unfold BoundingSieve.multSum
  show ∑ e ∈ (range x).image (fun n => n * (n + d)), (if m ∣ e then (1 : ℝ) else 0) = _
  rw [sum_image fun a _ b _ h => mul_add_injective d h, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one]

open Classical in
theorem twinSieve_abs_rem_le {m : ℕ} (hm : Squarefree m) :
    |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m| ≤
      2 ^ #m.primeFactors := by
  have h := abs_card_dvd_sub_le d x m hm
  have hnu : (twinSieve d x Y hd hY).nu m = 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} / m := by
    show nu d m = _
    rw [nu_apply d hm.ne_zero, rho_of_squarefree d hm]
  have htot : (twinSieve d x Y hd hY).totalMass = x := rfl
  rw [BoundingSieve.rem, twinSieve_multSum, hnu, htot, div_mul_eq_mul_div]
  refine h.trans (pow_le_pow_right₀ (by norm_num) (card_le_card (filter_subset _ _)))

theorem twinSieve_errSum_le :
    (∑ m ∈ (twinSieve d x Y hd hY).prodPrimes.divisors,
      if (m : ℝ) ≤ (twinSieve d x Y hd hY).level then
        (3 : ℝ) ^ ω m * |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m|
      else 0) ≤ (Y : ℝ) ^ 4 := by
  classical
  have hlevel : (twinSieve d x Y hd hY).level = Y := rfl
  rw [hlevel, ← sum_filter]
  set F : Finset ℕ := (twinSieve d x Y hd hY).prodPrimes.divisors.filter
    (fun m : ℕ => (m : ℝ) ≤ (Y : ℝ)) with hF
  have hterm : ∀ m : ℕ, m ∈ F →
      (3 : ℝ) ^ ω m * |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m| ≤
        (Y : ℝ) ^ 3 := by
    intro m hm
    rw [hF, mem_filter] at hm
    have hsq : Squarefree m :=
      BoundingSieve.squarefree_of_mem_divisors_prodPrimes
        (s := (twinSieve d x Y hd hY).toBoundingSieve) hm.1
    have hω : ω m = #m.primeFactors := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
    rw [hω]
    calc (3 : ℝ) ^ #m.primeFactors *
          |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m|
        ≤ 3 ^ #m.primeFactors * 2 ^ #m.primeFactors :=
          mul_le_mul_of_nonneg_left (twinSieve_abs_rem_le d x Y hd hY hsq) (by positivity)
      _ = 6 ^ #m.primeFactors := by rw [← mul_pow]; norm_num
      _ ≤ (m : ℝ) ^ 3 := six_pow_card_primeFactors_le hsq
      _ ≤ (Y : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm.2 3
  have hcard : #F ≤ Y := by
    have hsub : F ⊆ Icc 1 Y := by
      intro m hm
      rw [hF, mem_filter] at hm
      rw [mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hm.1, by exact_mod_cast hm.2⟩
    simpa using card_le_card hsub
  calc _ ≤ #F • (Y : ℝ) ^ 3 := sum_le_card_nsmul _ _ _ hterm
    _ ≤ (Y : ℝ) * (Y : ℝ) ^ 3 := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Y : ℝ) ^ 4 := by ring

end Erdos5
end

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
open Classical
include hd hY in
theorem solution (hd0 : d ≠ 0) (V : ℕ) (hV : 1 ≤ V) (hVY : (V * V) ^ 2 ≤ Y) :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + Y ^ 4 +
        x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 := by
  set s := twinSieve d x Y hd hY with hs
  have hbound := SelbergSieve.selberg_bound_simple s
  have herr := twinSieve_errSum_le d x Y hd hY
  have hpairs := card_prime_pairs_le_siftedSum d x Y hd hY
  have hS := Erdos5.SieveAux.selbergBoundingSum_ge_sum_div s
    (fun p hp hpY => (Erdos5.SieveAux.prime_dvd_primorial_iff Y p hp).2 (by
      have : (p : ℝ) ≤ (Y : ℝ) := hpY
      exact_mod_cast this))
    (nu_completelyMultiplicative d) (nu_nonneg d)
    (fun p hp hpP => s.nu_lt_one_of_prime p hp hpP)
  have hW : V * V ≤ ⌊Real.sqrt s.level⌋₊ := by
    refine Nat.le_floor ?_
    refine Real.le_sqrt_of_sq_le ?_
    show ((V * V : ℕ) : ℝ) ^ 2 ≤ (Y : ℝ)
    exact_mod_cast hVY
  have hsum := sum_nu_ge d hd0 V _ hW
  have hH : 0 < ∑ a ∈ Icc 1 V, 1 / (a : ℝ) :=
    sum_pos (fun a ha => by
      have : 0 < a := (mem_Icc.1 ha).1
      positivity) ⟨1, mem_Icc.2 ⟨le_rfl, hV⟩⟩
  have hprod : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
  have hlow : 0 < (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 *
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by positivity
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 := by
    have htot : s.totalMass = x := rfl
    have hH0 := hH.ne'
    have hprod0 := hprod.ne'
    rw [htot]
    calc (x : ℝ) / s.selbergBoundingSum
        ≤ x / ((∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlow (hsum.trans hS)
      _ = _ := by rw [prod_inv_distrib]; field_simp
  linarith
