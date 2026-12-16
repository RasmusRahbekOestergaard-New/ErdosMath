import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (e : Sym2 V) : S.sgn e + S.sgn e = 0 := by
  unfold sgn; split_ifs <;> decide
