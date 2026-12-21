import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * √(x : ℝ) * log x ^ 2 ≤ x := by
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound hK)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog : 0 ≤ log (x : ℝ) := log_nonneg hx1'
  set u : ℝ := (x : ℝ) ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := rpow_nonneg hx0 _
  have hu2 : u ^ 2 = √(x : ℝ) := by
    rw [hu, ← rpow_natCast, ← rpow_mul hx0, sqrt_eq_rpow]; norm_num
  have hu4 : u ^ 4 = x := by
    rw [hu, ← rpow_natCast, ← rpow_mul hx0]; norm_num
  rw [norm_of_nonneg hlog, norm_of_nonneg hu0] at hx
  have hc0 : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * log (x : ℝ) ≤ u := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0] at hx
    linarith
  have h2 : log (x : ℝ) ≤ u := by nlinarith [abs_nonneg K]
  have h3 : K * log (x : ℝ) ≤ u := by nlinarith [le_abs_self K]
  rw [← hu2]
  calc K * u ^ 2 * log (x : ℝ) ^ 2 = u ^ 2 * (K * log (x : ℝ)) * log (x : ℝ) := by ring
    _ ≤ u ^ 2 * u * u := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 hlog (by positivity)
    _ = u ^ 4 := by ring
    _ = x := hu4
