import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_im (a b : ZMod q) : (kloosterman a b).im = 0 := by sorry
