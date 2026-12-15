import Mathlib
import Definitions.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488
theorem solution {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ T ∈ Ico a b, (1 / (T : ℝ)) ≤ log ((b : ℝ) - 1) - log ((a : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    have hstep : 1 / (b : ℝ) ≤ log (b : ℝ) - log ((b : ℝ) - 1) := by
      have hpos : (0 : ℝ) < b / (b - 1) := div_pos (by linarith) (by linarith)
      have := one_sub_inv_le_log_of_pos hpos
      rw [log_div (by linarith) (by linarith), inv_div] at this
      have e : 1 - ((b : ℝ) - 1) / b = 1 / b := by field_simp; ring
      linarith
    push_cast
    simp only [add_sub_cancel_right]
    linarith
