import Mathlib

open Finset
variable {P : ℕ} [NeZero P]
omit [NeZero P] in

theorem ElliottHalberstam.sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ 1 + Real.log N := by sorry
