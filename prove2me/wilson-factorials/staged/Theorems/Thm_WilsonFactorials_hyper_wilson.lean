import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.hyper_wilson (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (WilsonFactorials.hyperFactorial (p - 1) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (doubleFactorial (p - 1) : ZMod p) := by sorry
