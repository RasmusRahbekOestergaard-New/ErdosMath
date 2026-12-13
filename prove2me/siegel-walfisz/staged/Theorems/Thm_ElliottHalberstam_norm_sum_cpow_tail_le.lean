import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_cpow_tail_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by sorry
