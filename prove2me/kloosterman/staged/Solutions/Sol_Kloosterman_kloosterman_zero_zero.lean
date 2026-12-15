import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution : kloosterman (0 : ZMod q) 0 = q.totient := by
  simp [kloosterman, ZMod.card_units_eq_totient]
