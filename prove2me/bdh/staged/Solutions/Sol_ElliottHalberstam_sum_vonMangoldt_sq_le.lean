import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ 7 * x * Real.log x := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log x := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
        refine vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (mem_Ioc.1 hn).1
        · exact (Nat.cast_le.2 (mem_Ioc.1 hn).2).trans (Nat.floor_le (by linarith))
    _ = Chebyshev.psi x * Real.log x := by rw [← sum_mul]; rfl
    _ ≤ (7 * x) * Real.log x := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        refine (Chebyshev.psi_le_const_mul_self (by linarith)).trans ?_
        have : Real.log 4 ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
        nlinarith
    _ = 7 * x * Real.log x := by ring
