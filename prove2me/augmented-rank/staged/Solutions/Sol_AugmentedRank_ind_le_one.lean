import Mathlib
import Definitions.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
theorem solution (e : Finset (Fin n)) (i : Fin n) : ind e i ≤ 1 := by
  unfold ind; split_ifs <;> simp
