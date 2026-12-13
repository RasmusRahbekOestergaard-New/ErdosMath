import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_S_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) :
    ‖S N α‖ ≤ V * Real.log N + 4 * Real.log (N + 1) * TI q N U +
      Real.log (N + 1) * TI q N (U * V) +
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by sorry
