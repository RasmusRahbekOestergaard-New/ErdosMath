import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * log n) ≤ Nat.primeCounting n := by
  filter_upwards [eventually_ge_atTop 200] with n hn
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith)
  have h1 := Chebyshev.psi_ge n
  have h2 := Chebyshev.psi_le_primeCounting_mul_log n
  have hlog2 := log_two_gt_d9
  -- `log (n + 1) ≤ 2 √(n + 1) ≤ 0.18 n`
  have h3 : log ((n : ℝ) + 1) ≤ 0.18 * n := by
    have hs : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by linarith)
    have h4 : log ((n : ℝ) + 1) = 2 * log (√((n : ℝ) + 1)) := by
      rw [log_sqrt (by linarith)]; ring
    have h5 := log_le_sub_one_of_pos hs
    have h6 : √((n : ℝ) + 1) ≤ 0.09 * n := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith
