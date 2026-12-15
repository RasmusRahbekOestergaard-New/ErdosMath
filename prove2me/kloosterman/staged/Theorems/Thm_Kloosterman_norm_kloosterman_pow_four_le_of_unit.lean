import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.norm_kloosterman_pow_four_le_of_unit (a : (ZMod p)ˣ) (b : ZMod p) :
    ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by sorry
