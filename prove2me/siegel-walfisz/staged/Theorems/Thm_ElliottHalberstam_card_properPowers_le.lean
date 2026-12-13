import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.card_properPowers_le (X q : ℕ) (a : ZMod q) :
    #(properPowers X q a) ≤
      ∑ k ∈ Icc 2 (Nat.log 2 X), #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a} := by sorry
