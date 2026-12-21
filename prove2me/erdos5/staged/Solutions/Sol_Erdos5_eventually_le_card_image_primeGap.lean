import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps
import Theorems.Thm_Erdos5_eventually_sqrt_mul_log_sq_le
import Theorems.Thm_Erdos5_sum_sq_prod_primeFactors_inv_le
import Theorems.Thm_Erdos5_card_gap_mem_le
import Theorems.Thm_Erdos5_eventually_le_card_goodIndices

section
open Finset Filter Real
open scoped Topology

namespace Erdos5

theorem one_le_primeGap (n : ℕ) : 1 ≤ primeGap n := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  unfold primeGap
  omega

end Erdos5
end

open Finset Filter Real
open scoped Topology
open Erdos5
set_option maxHeartbeats 1000000 in
theorem solution :
    ∀ᶠ x : ℕ in atTop,
      1 / (32 * 1769472 ^ 2) * log (x : ℝ) ≤ #((goodIndices x).image primeGap) := by
  classical
  filter_upwards [eventually_ge_atTop (2 ^ 64), eventually_sqrt_mul_log_sq_le 100000,
    eventually_le_card_goodIndices] with x c1 c2 c3
  by_contra hcon
  push Not at hcon
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) c1
    exact_mod_cast this
  set L := log (x : ℝ) with hLdef
  have hL16 : 16 ≤ L := by
    have h64 : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast c1
    have h1 : log ((2 : ℝ) ^ 64) ≤ L := log_le_log (by positivity) h64
    rw [log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1
    linarith
  have hL0 : 0 < L := by linarith
  set r := √(x : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_sqrt.2 hx1
  set E := (goodIndices x).image primeGap with hE
  set D := ⌊32 * L⌋₊ with hD
  have hDle : (D : ℝ) ≤ 32 * L := Nat.floor_le (by positivity)
  have hED : E ⊆ Icc 1 D := by
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hg
    rw [goodIndices, mem_filter] at hn
    exact mem_Icc.2 ⟨one_le_primeGap n, Nat.le_floor hn.2.2.2⟩
  set W := ∑ g ∈ E, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ with hW
  have hW0 : 0 ≤ W := sum_nonneg fun g _ => prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    rw [inv_nonneg]; linarith
  have hcount := card_gap_mem_le x c1 E (fun g hg => (mem_Icc.1 (hED hg)).1) (goodIndices x)
    (filter_subset _ _) (fun n hn => mem_image_of_mem _ hn)
  -- Cauchy–Schwarz and the second moment
  have hCS : W ^ 2 ≤ #E * ∑ g ∈ E, (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ))
      (fun g => ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  have h2nd : ∑ g ∈ E, (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ 729 * D :=
    (sum_le_sum_of_subset_of_nonneg hED fun _ _ _ => sq_nonneg _).trans
      (sum_sq_prod_primeFactors_inv_le D)
  have hW2 : W ^ 2 ≤ (L / 65536) ^ 2 := by
    calc W ^ 2 ≤ #E * (729 * D) := hCS.trans (mul_le_mul_of_nonneg_left h2nd (Nat.cast_nonneg _))
      _ ≤ (1 / (32 * 1769472 ^ 2) * L) * (729 * (32 * L)) :=
          mul_le_mul hcon.le (by linarith) (by positivity) (by positivity)
      _ = (L / 65536) ^ 2 := by ring
  have hWle : W ≤ L / 65536 := by
    exact (abs_le_of_sq_le_sq' hW2 (by positivity)).2
  have hQ : 100000 * (r * L ^ 2) ≤ x := by rw [← mul_assoc]; exact c2
  have hx0 : (0 : ℝ) < x := by linarith
  -- multiply everything by `L`
  have e1 : (x : ℝ) / 8 ≤ #(goodIndices x) * L := by
    rw [div_le_iff₀ (by positivity)] at c3
    linarith
  have e2 : (#(goodIndices x) : ℝ) * L ≤
      1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L + x / 16 := by
    have h1 : (#(goodIndices x) : ℝ) * L ≤
        (#E * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L :=
      mul_le_mul_of_nonneg_right hcount hL0.le
    have h2 : (#E : ℝ) * (1 + 2 * r) * L ≤ 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcon.le (by linarith)) hL0.le
    have h3 : 4096 * ((x : ℝ) / L ^ 2) * W * L ≤ 4096 * (x / L ^ 2) * (L / 65536) * L := by
      have : 0 ≤ 4096 * ((x : ℝ) / L ^ 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle this) hL0.le
    have h4 : 4096 * ((x : ℝ) / L ^ 2) * (L / 65536) * L = x / 16 := by
      field_simp; norm_num
    have h5 : ((#E : ℝ) * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L =
        #E * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * W * L := by ring
    calc (#(goodIndices x) : ℝ) * L ≤ (#E * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L := h1
      _ = #E * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * W * L := h5
      _ ≤ 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L +
            4096 * (x / L ^ 2) * (L / 65536) * L := add_le_add h2 h3
      _ = _ := by rw [h4]
  have t4 : 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L ≤ r * L ^ 2 := by
    have h1 : (1 : ℝ) / (32 * 1769472 ^ 2) ≤ 1 / 3 := by norm_num
    have h2 : 1 + 2 * r ≤ 3 * r := by linarith
    have h3 : 0 ≤ L * L := by positivity
    calc 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L
        = 1 / (32 * 1769472 ^ 2) * ((1 + 2 * r) * (L * L)) := by ring
      _ ≤ 1 / 3 * (3 * r * (L * L)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 h3) (by positivity) (by norm_num)
      _ = r * L ^ 2 := by ring
  linarith
