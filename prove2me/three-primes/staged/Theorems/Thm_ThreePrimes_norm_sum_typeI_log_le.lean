import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_typeI_log_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 1 ≤ N) (hU : U ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)‖ ≤
      4 * Real.log (N + 1) * TI q N U := by sorry
