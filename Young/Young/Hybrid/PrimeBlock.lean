/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Many primes in `(P, 8P]` not dividing `k`

From Chebyshev's bounds in Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`):
for `P ≥ 2^20`, the primes `p ∈ (P, 8P]` with `p ∤ k` satisfy
`#{p} · log P ≥ (P - log k)/2` (`card_primeBlock_mul_log_ge`).
-/

open Finset Real

namespace Young.Hybrid

/-- The primes `p ∈ (P, 8P]` with `p ∤ k`. -/
noncomputable def primeBlock (P : ℝ) (k : ℕ) : Finset ℕ :=
  (Ioc ⌊P⌋₊ ⌊8 * P⌋₊).filter fun p ↦ p.Prime ∧ ¬ p ∣ k

theorem mem_primeBlock {P : ℝ} (hP : 0 ≤ P) {k p : ℕ} (hp : p ∈ primeBlock P k) :
    p.Prime ∧ ¬ p ∣ k ∧ P < p ∧ (p : ℝ) ≤ 8 * P := by
  unfold primeBlock at hp
  rw [mem_filter, mem_Ioc] at hp
  refine ⟨hp.2.1, hp.2.2, ?_, ?_⟩
  · have := Nat.lt_floor_add_one P
    have h : (⌊P⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    linarith
  · exact (Nat.le_floor_iff (by positivity)).1 hp.1.2

/-- `θ(8P) - θ(P) ≥ P` for `P ≥ 2^20`. -/
theorem theta_block_ge {P : ℝ} (hP : 2 ^ 20 ≤ P) :
    P ≤ Chebyshev.theta (8 * P) - Chebyshev.theta P := by
  have hP0 : 0 ≤ P := by linarith
  have h1 := Chebyshev.theta_ge' (x := 8 * P) (by linarith)
  have h2 := Chebyshev.theta_le_log4_mul_x hP0
  set y := 8 * P with hy
  have hy0 : 0 ≤ y := by positivity
  set s := √(√y) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = y := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, Real.sq_sqrt hy0]
  have hs50 : 50 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < 50 ^ 4 := by
      exact pow_lt_pow_left₀ h hs0 (by norm_num)
    nlinarith
  have hspos : 0 < s := by linarith
  have hlogy : log y ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hspos
    push_cast; linarith
  have hlog2y : log (y + 2) ≤ 1 + 4 * s := by
    have : log (y + 2) ≤ log (2 * y) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have := Real.log_two_lt_d9
    linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hsq : √y = s ^ 2 := hs2.symm
  rw [hsq] at h1
  have hlogy0 : 0 ≤ log y := Real.log_nonneg (by linarith)
  have hP' : P = s ^ 4 / 8 := by rw [hs4]; linarith
  rw [hlog4] at h2
  have key : 2 * s ^ 2 * log y ≤ 8 * s ^ 3 := by nlinarith
  have hs3 : 0 ≤ s ^ 3 := by positivity
  nlinarith

/-- The `θ`-sum over the block `(P, 8P]`. -/
theorem sum_log_block {P : ℝ} (hP : 0 ≤ P) :
    Chebyshev.theta (8 * P) - Chebyshev.theta P =
      ∑ p ∈ (Ioc ⌊P⌋₊ ⌊8 * P⌋₊).filter Nat.Prime, log p := by
  unfold Chebyshev.theta
  have hle : ⌊P⌋₊ ≤ ⌊8 * P⌋₊ := Nat.floor_le_floor (by linarith)
  simp only [sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]
  ring

theorem sum_log_primes_dvd_le {k : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ k) (hk : 1 ≤ k) :
    ∑ p ∈ S, log (p : ℝ) ≤ log k := by
  have hdvd : (∏ p ∈ S, p) ∣ k :=
    Finset.prod_primes_dvd k (fun p hp ↦ (hS p hp).1.prime) (fun p hp ↦ (hS p hp).2)
  have hle : (∏ p ∈ S, p) ≤ k := Nat.le_of_dvd (by omega) hdvd
  rw [← Real.log_prod (fun p hp ↦ by exact_mod_cast (hS p hp).1.ne_zero)]
  have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp ↦ by exact_mod_cast (hS p hp).1.pos
  refine Real.log_le_log hpos ?_
  have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ k := by exact_mod_cast hle
  simpa using this

/-- **Many primes in `(P, 8P]` not dividing `k`.** -/
theorem card_primeBlock_mul_log_ge {P : ℝ} (hP : 2 ^ 20 ≤ P) {k : ℕ} (hk : 1 ≤ k) :
    (P - log k) / 2 ≤ (primeBlock P k).card * log P := by
  classical
  have hP0 : 0 ≤ P := by linarith
  have h1 := theta_block_ge hP
  rw [sum_log_block hP0] at h1
  set I := Ioc ⌊P⌋₊ ⌊8 * P⌋₊
  have hsplit : ∑ p ∈ I.filter Nat.Prime, log (p : ℝ) =
      ∑ p ∈ I.filter (fun p ↦ p.Prime ∧ p ∣ k), log (p : ℝ) +
        ∑ p ∈ primeBlock P k, log (p : ℝ) := by
    unfold primeBlock
    rw [← sum_filter_add_sum_filter_not (I.filter Nat.Prime) (· ∣ k), filter_filter,
      filter_filter]
  have h2 := sum_log_primes_dvd_le (I.filter (fun p ↦ p.Prime ∧ p ∣ k))
    (fun p hp ↦ (mem_filter.1 hp).2) hk
  have hlog8 : log (8 * P) ≤ 2 * log P := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have h3 : ∑ p ∈ primeBlock P k, log (p : ℝ) ≤ (primeBlock P k).card * (2 * log P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpp, -, hPp, hp8⟩ := mem_primeBlock hP0 hp
    exact (Real.log_le_log (by exact_mod_cast hpp.pos) hp8).trans hlog8
  linarith

end Young.Hybrid
