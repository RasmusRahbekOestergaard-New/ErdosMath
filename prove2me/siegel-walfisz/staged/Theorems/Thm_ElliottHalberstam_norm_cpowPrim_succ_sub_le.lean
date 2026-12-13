import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_cpowPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by sorry
