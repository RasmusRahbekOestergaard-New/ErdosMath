import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * Real.log N ^ 4 ≤ ε * Real.sqrt N := by
  have ho := isLittleO_log_rpow_rpow_atTop (r := (4 : ℝ)) (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := ho.def (c := ε / 6) (by positivity)
  have hb' := tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hb', eventually_ge_atTop 1] with N hN hN1
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hN
  rw [show Real.log N ^ (4 : ℝ) = Real.log N ^ (4 : ℕ) by norm_cast,
    ← Real.sqrt_eq_rpow] at hN
  linarith
