import Mathlib
import Definitions.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution (a b : ZMod q) : ‖kloosterman a b‖ ≤ q.totient := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.card_units_eq_totient]
