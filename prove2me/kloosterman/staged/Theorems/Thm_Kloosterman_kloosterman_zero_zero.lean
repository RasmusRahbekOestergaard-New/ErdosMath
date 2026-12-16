import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_zero_zero : kloosterman (0 : ZMod q) 0 = q.totient := by sorry
