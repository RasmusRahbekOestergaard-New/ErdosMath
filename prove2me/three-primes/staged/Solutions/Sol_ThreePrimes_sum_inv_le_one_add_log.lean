import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_TP_ThreePrimes_CircleMethod
import Theorems.Thm_ElliottHalberstam_sum_inv_le_one_add_log

open Finset ElliottHalberstam
open ThreePrimes
theorem solution (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / j ≤ 1 + Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hlog : Real.log ((J : ℝ) / (J + 1)) ≤ (J : ℝ) / (J + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hJ0.ne' (by positivity)] at hlog
    have e : (J : ℝ) / (J + 1) - 1 = -(1 / (J + 1)) := by field_simp; ring
    push_cast
    linarith
