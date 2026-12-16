import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.norm_kloosterman_le (a b : ZMod q) : ‖kloosterman a b‖ ≤ q.totient := by sorry
