import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.sum_norm_sq_kloosterman :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 2 = (q : ℝ) ^ 2 * q.totient := by sorry
