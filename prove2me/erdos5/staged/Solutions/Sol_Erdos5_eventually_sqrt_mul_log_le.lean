import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (K : ℝ) :
    ∀ᶠ y : ℕ in atTop, K * √(y : ℝ) * log y ≤ y := by
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hK)
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hlog : 0 ≤ log (y : ℝ) := log_nonneg hy1'
  rw [← sqrt_eq_rpow, norm_of_nonneg hlog, norm_of_nonneg (sqrt_nonneg _)] at hy
  have hs : 0 ≤ √(y : ℝ) := sqrt_nonneg _
  have hss : √(y : ℝ) * √(y : ℝ) = y := mul_self_sqrt (by linarith)
  have h1 : (|K| + 1) * log (y : ℝ) ≤ √(y : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hy
    linarith
  have h2 : K * log (y : ℝ) ≤ √(y : ℝ) := by
    have : K ≤ |K| + 1 := by linarith [le_abs_self K]
    nlinarith
  nlinarith
