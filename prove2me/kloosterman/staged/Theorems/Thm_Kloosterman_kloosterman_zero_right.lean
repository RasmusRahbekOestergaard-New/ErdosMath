import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_zero_right {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    kloosterman a 0 = -1 := by sorry
