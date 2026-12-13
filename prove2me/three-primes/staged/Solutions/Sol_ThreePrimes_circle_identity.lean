import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod
import Theorems.Thm_ThreePrimes_sum_e_int_mul_div
import Theorems.Thm_ThreePrimes_dvd_iff_eq_zero_of_abs_lt
import Theorems.Thm_ThreePrimes_S_cube_mul_e

open Finset Complex ArithmeticFunction
open ThreePrimes
theorem solution {N M : ℕ} (hM : 2 * N < M) :
    (M : ℂ) * R N = ∑ j ∈ range M, S N (j / M) ^ 3 * e (-(N * j / M)) := by
  have hM0 : 0 < M := by omega
  simp_rw [S_cube_mul_e]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← mul_sum]
  have key : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      ∑ j ∈ range M, e (((a : ℝ) + b + c - N) * j / M) =
        if a + b + c = N then (M : ℂ) else 0 := by
    intro a ha b hb c hc
    simp only [mem_Icc] at ha hb hc
    have := sum_e_int_mul_div hM0 (a + b + c - N : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((a : ℤ) + b + c - N)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : a + b + c = N
    · have : (a : ℤ) + b + c - N = 0 := by omega
      simp [h, this]
    · have : ¬ (M : ℤ) ∣ (a : ℤ) + b + c - N := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [h, this]
  rw [R]
  push_cast [Complex.ofReal_sum]
  rw [mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [key a ha b hb c hc]
  split_ifs <;> simp; ring
