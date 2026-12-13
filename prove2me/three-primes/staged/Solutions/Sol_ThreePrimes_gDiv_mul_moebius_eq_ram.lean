import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries
import Theorems.Thm_ThreePrimes_ram_eq_sum_divisors

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((gDiv N * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) = ram q (-(N : ℤ)) := by
  rw [ram_eq_sum_divisors hq, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ gDiv N a * (μ : ArithmeticFunction ℝ) b), sum_filter]
  push_cast
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp only [gDiv_apply, intCoe_apply, Int.dvd_neg, Int.natCast_dvd_natCast]
  by_cases h : d ∣ N
  · simp [h, hd0]
  · simp [h]
