import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.one_add_log_le_two_mul {q : ℕ} [NeZero q] {r r' : ℝ} (hr1 : 1 ≤ r) (hr' : 1 ≤ r')
    (h : r' ≤ 2 * r) :
    1 + Real.log (q * r') ≤ 2 * (1 + Real.log (q * r)) := by sorry
