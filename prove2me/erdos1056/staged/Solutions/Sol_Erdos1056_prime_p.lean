import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import Definitions.Def_Erdos1056

theorem solution : Nat.Prime 34614961 := by
  norm_num
