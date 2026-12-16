import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_unit_eq (b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (u : ZMod q) b = kloosterman 1 (b * (u : ZMod q)) := by sorry
