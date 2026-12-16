import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.super_wilson (p : ℕ) (hp : p.Prime) :
    superFactorial (p - 1) ≡ doubleFactorial (p - 1) [MOD p] := by sorry
