import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction
import Theorems.Thm_ThreePrimes_K3_ge

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution (N : ℕ) (hN : 8 ≤ N) : (N : ℝ) ^ 2 / 16 ≤ K3 N := by
  refine le_trans ?_ (K3_ge N)
  have h : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
    have h3 : N ≤ 3 * (N / 3) + 2 := by omega
    have h3' : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 ≤ (N : ℝ) / 4 := by positivity
  calc (N : ℝ) ^ 2 / 16 = ((N : ℝ) / 4) ^ 2 := by ring
    _ ≤ ((N / 3 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
