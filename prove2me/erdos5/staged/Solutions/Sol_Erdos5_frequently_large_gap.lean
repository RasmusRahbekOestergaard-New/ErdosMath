import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_exists_cover
import Theorems.Thm_Erdos5_exists_composite_run
import Theorems.Thm_Erdos5_exists_primeGap_gt
import Theorems.Thm_Erdos5_exists_prod_primesBelow_le
import Theorems.Thm_Erdos5_eventually_primeCounting_le_two
import Theorems.Thm_Erdos5_eventually_le_primeCounting
import Theorems.Thm_Erdos5_card_primes_Ioc
import Theorems.Thm_Erdos5_eventually_sqrt_mul_log_le

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (C : ℕ) (hC : 1 ≤ C) :
    ∃ᶠ n : ℕ in atTop, (C : ℝ) * log n ≤ 64 * primeGap n := by
  rw [frequently_atTop]
  intro n₀
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨z, hz⟩ := exists_prod_primesBelow_le (ε := 1 / (2 * (C : ℝ) ^ 2)) (by positivity)
  set δ := ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) with hδdef
  have hδ0 : 0 ≤ δ := prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  set K : ℝ := 2 ^ (z + 1).primesBelow.card * √(C : ℝ) with hK
  have htC : Tendsto (fun y : ℕ => C * y) atTop atTop :=
    tendsto_atTop_mono (fun y => Nat.le_mul_of_pos_left y hC) tendsto_id
  have ht16 : Tendsto (fun y : ℕ => 16 * y) atTop atTop :=
    tendsto_atTop_mono (fun y => Nat.le_mul_of_pos_left y (by norm_num)) tendsto_id
  obtain ⟨y, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (((htC.eventually eventually_primeCounting_le_two).and <|
      eventually_primeCounting_le_two.and <|
      (ht16.eventually eventually_le_primeCounting).and <|
      (eventually_sqrt_mul_log_le K).and <|
      (eventually_ge_atTop 16).and <|
      (eventually_ge_atTop z).and <|
      Nat.tendsto_primeCounting.eventually_ge_atTop (n₀ + 1))).exists
  have hy16 : (16 : ℝ) ≤ y := by exact_mod_cast h5
  have hy0 : (0 : ℝ) < y := by linarith
  have hℓ : 0 < log (y : ℝ) := log_pos (by linarith)
  -- the counting hypothesis of the covering lemma
  have hA : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt : ℕ) : ℝ) ≤ y / log y := by
    rw [le_div_iff₀ hℓ]
    have hsq : ((C * y).sqrt : ℝ) ≤ √(C : ℝ) * √(y : ℝ) := by
      rw [← sqrt_mul (by positivity)]
      exact_mod_cast nat_sqrt_le_real_sqrt
    have : (2 : ℝ) ^ (z + 1).primesBelow.card * ((C * y).sqrt : ℝ) ≤ K * √(y : ℝ) := by
      rw [hK, mul_assoc]; gcongr
    push_cast
    calc (2 : ℝ) ^ (z + 1).primesBelow.card * ((C * y).sqrt : ℝ) * log y
        ≤ K * √(y : ℝ) * log y := by gcongr
      _ ≤ y := h4
  have hB : ((C * Nat.primeCounting (C * y) : ℕ) : ℝ) ≤ 2 * (C : ℝ) ^ 2 * (y / log y) := by
    push_cast at h1 ⊢
    have hlog : log (y : ℝ) ≤ log ((C : ℝ) * y) := log_le_log hy0 (by nlinarith)
    have : (Nat.primeCounting (C * y) : ℝ) ≤ 2 * (C * y) / log y :=
      h1.trans (by gcongr)
    calc (C : ℝ) * Nat.primeCounting (C * y) ≤ C * (2 * (C * y) / log y) := by gcongr
      _ = 2 * (C : ℝ) ^ 2 * (y / log y) := by ring
  have hyℓ : 0 ≤ (y : ℝ) / log y := by positivity
  have hL : 2 * ((y : ℝ) / log y) ≤ ((Ioc y (16 * y)).filter Nat.Prime).card := by
    rw [card_primes_Ioc y (16 * y) (by omega),
      Nat.cast_sub (Nat.monotone_primeCounting (by omega))]
    push_cast at h3
    have hlog16 : log (16 * (y : ℝ)) ≤ 2 * log y := by
      rw [log_mul (by norm_num) hy0.ne']
      linarith [log_le_log (by norm_num : (0 : ℝ) < 16) hy16]
    have h8 : 4 * ((y : ℝ) / log y) ≤ Nat.primeCounting (16 * y) := by
      refine le_trans ?_ h3
      have hlog16pos : 0 < log (16 * (y : ℝ)) := log_pos (by linarith)
      rw [le_div_iff₀ (by linarith)]
      have hcancel : (y : ℝ) / log y * log y = y := div_mul_cancel₀ _ hℓ.ne'
      nlinarith [mul_le_mul_of_nonneg_left hlog16 hyℓ]
    have h9 : (Nat.primeCounting y : ℝ) ≤ 2 * ((y : ℝ) / log y) := by
      rw [← mul_div_assoc]; exact h2
    linarith
  have hcount : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt +
      C * Nat.primeCounting (C * y) : ℕ) : ℝ) * δ ≤ ((Ioc y (16 * y)).filter Nat.Prime).card := by
    rw [Nat.cast_add]
    have hsum : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt : ℕ) : ℝ) +
        ((C * Nat.primeCounting (C * y) : ℕ) : ℝ) ≤ 3 * (C : ℝ) ^ 2 * (y / log y) := by
      have : (y : ℝ) / log y ≤ (C : ℝ) ^ 2 * (y / log y) :=
        le_mul_of_one_le_left hyℓ (by nlinarith)
      linarith
    calc _ ≤ 3 * (C : ℝ) ^ 2 * (y / log y) * (1 / (2 * (C : ℝ) ^ 2)) :=
          mul_le_mul hsum hz hδ0 (by positivity)
      _ = 3 / 2 * ((y : ℝ) / log y) := by field_simp
      _ ≤ 2 * ((y : ℝ) / log y) := by linarith
      _ ≤ _ := hL
  obtain ⟨a, ha⟩ := exists_cover C z y (16 * y) h6 (by omega) hcount
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_composite_run a (16 * y) (C * y) ha
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_primeGap_gt N (C * y) (by omega) hN3
  refine ⟨n, ?_, ?_⟩
  · have : Nat.primeCounting y ≤ Nat.primeCounting N := Nat.monotone_primeCounting (by omega)
    omega
  · have hgap : (C : ℝ) * y ≤ primeGap n := by exact_mod_cast hn3.le
    have hlogn : log (n : ℝ) ≤ 64 * y := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      have hNle : (N : ℝ) ≤ (16 * (y : ℝ) + 1) * 4 ^ (16 * y) := by
        have := hN2.trans (Nat.mul_le_mul_left _ (primorial_le_four_pow (16 * y)))
        exact_mod_cast this
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn2
      calc log (n : ℝ) ≤ log ((16 * (y : ℝ) + 1) * 4 ^ (16 * y)) :=
            log_le_log hn0' (hnN.trans hNle)
        _ = log (16 * (y : ℝ) + 1) + (16 * y : ℕ) * log 4 := by
            rw [log_mul (by positivity) (by positivity), log_pow]
        _ ≤ 16 * y + (16 * y : ℕ) * 3 := by
            have h10 := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 16 * (y : ℝ) + 1)
            have h11 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
            have : (0 : ℝ) ≤ ((16 * y : ℕ) : ℝ) := by positivity
            nlinarith
        _ = 64 * y := by push_cast; ring
    nlinarith
