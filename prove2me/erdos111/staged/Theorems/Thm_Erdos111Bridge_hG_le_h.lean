import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.hG_le_h (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : hG G n ≤ h G n := by sorry
