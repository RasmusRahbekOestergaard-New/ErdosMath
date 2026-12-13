import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast
    have h1 : (1 : ℝ) - 1 / ((K : ℝ) + 1) ^ 2 = K * (K + 2) / (K + 1) ^ 2 := by
      field_simp; ring
    rw [h1]
    field_simp
    ring
