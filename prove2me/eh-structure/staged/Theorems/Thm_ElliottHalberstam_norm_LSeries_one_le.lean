import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_LSeries_one_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by sorry
