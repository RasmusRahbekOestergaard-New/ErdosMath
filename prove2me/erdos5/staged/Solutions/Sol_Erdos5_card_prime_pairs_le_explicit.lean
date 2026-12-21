import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve
import Theorems.Thm_Erdos5_card_prime_pairs_le
import Theorems.Thm_Erdos5_card_prime_pairs_odd

section
set_option lang.lemmaCmd true

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve Sieve

noncomputable section
namespace Erdos5.SieveAux

/-
Proposed generalisation :

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve)
    (hnu : CompletelyMultiplicative s.nuDivSelf) (hnu_nonneg : ∀ n, 0 ≤ s.nuDivSelf n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nuDivSelf p < 1):
    s.selbergBoundingSum ≥ ∑ m in
      (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes),
      s.nu m
-/

section HarmonicLog
open Nat Finset

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc_right
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (Nat.le_ceil y).trans
    norm_cast
    exact Nat.ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

end HarmonicLog

end Erdos5.SieveAux
end

section
open Finset Filter Real
open scoped Topology

namespace Erdos5

theorem sqrt_sqrt_pow_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n)) ^ 4 ≤ n := by
  have h1 : Nat.sqrt (Nat.sqrt n) ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _
  have h2 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' _
  calc Nat.sqrt (Nat.sqrt n) ^ 4 = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ n := h2

theorem lt_sqrt_sqrt_succ_pow (n : ℕ) : n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
  have h1 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  calc n < (Nat.sqrt n + 1) ^ 2 := h2
    _ ≤ ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = _ := by ring

end Erdos5
end

open Finset Filter Real
open scoped Topology
open Erdos5
open Classical
theorem solution (x g : ℕ) (hx : 2 ^ 64 ≤ x) (hg : 1 ≤ g) :
    ((#{n ∈ range x | n.Prime ∧ (n + g).Prime} : ℕ) : ℝ) ≤
      1 + 2 * √(x : ℝ) +
        4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) hx
    exact_mod_cast this
  have hL : 64 * log 2 ≤ log (x : ℝ) := by
    have : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast hx
    calc 64 * log 2 = log ((2 : ℝ) ^ 64) := by rw [log_pow]; norm_num
      _ ≤ log x := log_le_log (by positivity) this
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hLpos : 0 < log (x : ℝ) := by linarith
  have hw : 0 ≤ ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      rw [inv_nonneg]; linarith
  have hmain_nonneg : 0 ≤ 4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) *
      (x / log x ^ 2) := by positivity
  rcases Nat.even_or_odd g with hev | hodd
  swap
  · have h1 : ((#{n ∈ range x | n.Prime ∧ (n + g).Prime} : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast card_prime_pairs_odd x g hodd
    have : 0 ≤ √(x : ℝ) := sqrt_nonneg _
    linarith
  set Y := Nat.sqrt (Nat.sqrt (Nat.sqrt x)) with hY
  set V := Nat.sqrt (Nat.sqrt Y) with hV
  have hY8 : Y ^ 8 ≤ x := by
    have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt x) := Nat.sqrt_le' _
    calc Y ^ 8 = (Y ^ 2) ^ 4 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt x) ^ 4 := Nat.pow_le_pow_left h1 4
      _ ≤ x := sqrt_sqrt_pow_le x
  have hxY : x < (Y + 1) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt x) < (Y + 1) ^ 2 := Nat.lt_succ_sqrt' _
    calc x < (Nat.sqrt (Nat.sqrt x) + 1) ^ 4 := lt_sqrt_sqrt_succ_pow x
      _ ≤ ((Y + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = _ := by ring
  have hYV : Y < (V + 1) ^ 4 := lt_sqrt_sqrt_succ_pow Y
  have hxV : x < (V + 1) ^ 32 := by
    calc x < (Y + 1) ^ 8 := hxY
      _ ≤ ((V + 1) ^ 4) ^ 8 := Nat.pow_le_pow_left hYV 8
      _ = _ := by ring
  have hV1 : 1 ≤ V := by
    by_contra h
    have : V = 0 := by omega
    rw [this] at hxV
    have : (1 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  have hY1 : 1 ≤ Y := by
    by_contra h
    have : Y = 0 := by omega
    rw [this] at hxY
    have : (1 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  have hVY : (V * V) ^ 2 ≤ Y := by
    have h1 : V * V ≤ Nat.sqrt Y := Nat.sqrt_le _
    calc (V * V) ^ 2 ≤ Nat.sqrt Y ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ Y := Nat.sqrt_le' _
  have hsieve := card_prime_pairs_le g x Y hev hY1 (by omega) V hV1 hVY
  -- the harmonic sum
  have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hH : log (x : ℝ) / 64 ≤ ∑ a ∈ Icc 1 V, 1 / (a : ℝ) := by
    have h1 := Erdos5.SieveAux.log_le_sum_inv (V : ℝ) hV1'
    rw [Nat.floor_natCast] at h1
    simp_rw [← one_div] at h1
    refine le_trans ?_ h1
    have h2 : (x : ℝ) ≤ (2 * V) ^ 32 := by
      have : x ≤ (2 * V) ^ 32 := hxV.le.trans (Nat.pow_le_pow_left (by omega) 32)
      exact_mod_cast this
    have h3 : log (x : ℝ) ≤ 32 * (log 2 + log V) := by
      calc log (x : ℝ) ≤ log (((2 : ℝ) * V) ^ 32) := log_le_log (by linarith) h2
        _ = 32 * (log 2 + log V) := by
            rw [log_pow, log_mul (by norm_num) (by positivity)]; norm_num
    linarith
  have hHpos : 0 < ∑ a ∈ Icc 1 V, 1 / (a : ℝ) := lt_of_lt_of_le (by positivity) hH
  have hY4 : (Y : ℝ) ^ 4 ≤ √(x : ℝ) := by
    refine le_sqrt_of_sq_le ?_
    have : (Y ^ 4) ^ 2 ≤ x := by rw [← pow_mul]; exact hY8
    exact_mod_cast this
  have hYle : (Y : ℝ) ≤ (Y : ℝ) ^ 4 := by
    have : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
    exact_mod_cast this
  have hterm : (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) /
      (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 ≤
      4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by
    have hsq : (log (x : ℝ) / 64) ^ 2 ≤ (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH 2
    calc (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) /
          (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2
        ≤ (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (log (x : ℝ) / 64) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = _ := by field_simp; ring
  linarith
