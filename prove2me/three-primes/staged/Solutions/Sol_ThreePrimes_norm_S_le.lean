import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov
import Theorems.Thm_ThreePrimes_S_vaughan
import Theorems.Thm_ThreePrimes_norm_sum_low_le
import Theorems.Thm_ThreePrimes_norm_sum_typeI_log_le
import Theorems.Thm_ThreePrimes_norm_sum_typeI_conv_le
import Theorems.Thm_ThreePrimes_norm_sum_typeII_le

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) :
    ‖S N α‖ ≤ V * Real.log N + 4 * Real.log (N + 1) * TI q N U +
      Real.log (N + 1) * TI q N (U * V) +
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
  have hUN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (by omega)) hUV
  rw [S_vaughan N U V α]
  have h0 := norm_sum_low_le N V α
  have h1 := norm_sum_typeI_log_le hq hcop hα hN hUN
  have h2 := norm_sum_typeI_conv_le hq hcop hα (V := V) hN hUV
  have h3 := norm_sum_typeII_le hq hcop hα (N := N) hU hV
  set A0 := ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
  set A1 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) *
    e (n * α)
  set A2 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  set A3 := ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  have : ‖A0 + A1 - A2 + A3‖ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by
    calc ‖A0 + A1 - A2 + A3‖ ≤ ‖A0 + A1 - A2‖ + ‖A3‖ := norm_add_le _ _
      _ ≤ ‖A0 + A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_add_le _ _
  linarith
