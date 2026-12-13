import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
omit [NeZero P] in
theorem solution {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
    rw [Real.log_div (by positivity) hNpos.ne'] at h1
    have h2 : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / ((N : ℝ) + 1) := by
      field_simp; ring
    rw [h2] at h1
    push_cast
    linarith
