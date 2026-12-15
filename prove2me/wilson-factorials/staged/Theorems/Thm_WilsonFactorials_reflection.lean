import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.reflection {p : ℕ} [Fact p.Prime] (a b : ℕ) (h : a + b + 1 = p) :
    (a ! : ZMod p) * (b ! : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by sorry
