import Mathlib
import Definitions.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.card_pairsWith (k j : ℕ) :
    #(pairsWith V k j) = (Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j := by sorry
