import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.hyper_mul_super (n : ℕ) :
    WilsonFactorials.hyperFactorial n * superFactorial n = (n !) ^ (n + 1) := by sorry
