import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {q : ℕ} [NeZero q] {r r' : ℝ} (hr1 : 1 ≤ r) (hr' : 1 ≤ r')
    (h : r' ≤ 2 * r) :
    1 + Real.log (q * r') ≤ 2 * (1 + Real.log (q * r)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hr : 0 < r := by linarith
  have h1 : Real.log (q * r') ≤ Real.log (2 * (q * r)) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  rw [Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num)
    (mul_pos (show (0 : ℝ) < q by linarith) hr).ne'] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 : 0 ≤ Real.log (q * r) := Real.log_nonneg (by nlinarith)
  linarith
