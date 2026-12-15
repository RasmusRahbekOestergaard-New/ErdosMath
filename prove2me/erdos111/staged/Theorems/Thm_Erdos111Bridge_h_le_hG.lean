import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.h_le_hG (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n ≤ hG G n := by sorry
