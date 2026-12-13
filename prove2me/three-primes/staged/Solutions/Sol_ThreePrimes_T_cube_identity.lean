import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleShift
import Theorems.Thm_ThreePrimes_sum_e_int_mul_div
import Theorems.Thm_ThreePrimes_dvd_iff_eq_zero_of_abs_lt

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem e_zero : e 0 = 1 := by simp [e]

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem T_cube_mul_e (N M j : ℕ) (θ : ℝ) :
    T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
        e (((a : ℝ) + b + c - N) * j / M) * e (-(((a : ℝ) + b + c - N) * θ)) := by
  simp only [T, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [← e_add, ← e_add, ← e_add, ← e_add]
  congr 1
  ring

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution {N M : ℕ} (hM : 2 * N < M) (θ : ℝ) :
    ∑ j ∈ range M, T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) = M * K3 N := by
  have hM0 : 0 < M := by omega
  simp_rw [T_cube_mul_e]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← sum_mul]
  have key : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N, ∀ c ∈ Ioc 0 N,
      (∑ j ∈ range M, e (((a : ℝ) + b + c - N) * j / M)) * e (-(((a : ℝ) + b + c - N) * θ)) =
        if a + b + c = N then (M : ℂ) else 0 := by
    intro a ha b hb c hc
    simp only [mem_Ioc] at ha hb hc
    have := sum_e_int_mul_div hM0 (a + b + c - N : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((a : ℤ) + b + c - N)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : a + b + c = N
    · have h0 : (a : ℤ) + b + c - N = 0 := by omega
      have h0' : (a : ℝ) + b + c - N = 0 := by exact_mod_cast h0
      simp [h, h0, h0', e_zero]
    · have : ¬ (M : ℤ) ∣ (a : ℤ) + b + c - N := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [h, this]
  rw [K3]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [key a ha b hb c hc]
  split_ifs <;> simp
