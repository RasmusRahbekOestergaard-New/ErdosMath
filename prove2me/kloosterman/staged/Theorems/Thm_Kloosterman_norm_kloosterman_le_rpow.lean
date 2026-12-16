import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.norm_kloosterman_le_rpow {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by sorry
