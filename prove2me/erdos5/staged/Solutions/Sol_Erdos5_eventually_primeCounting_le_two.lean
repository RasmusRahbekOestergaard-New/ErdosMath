import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ 2 * n / log n := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num))
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  rw [Nat.floor_natCast] at hn
  have hlog4 : log 4 ≤ 3 / 2 := by
    have : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9
    linarith
  have hlogn : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
  refine hn.trans ?_
  gcongr
  linarith
