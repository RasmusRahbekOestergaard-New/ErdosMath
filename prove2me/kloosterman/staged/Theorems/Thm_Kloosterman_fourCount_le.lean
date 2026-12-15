import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.fourCount_le : fourCount p ≤ 3 * (p - 1) ^ 2 := by sorry
