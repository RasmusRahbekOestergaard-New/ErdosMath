import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.composite_double (n : ℕ) (ho : Odd n) (hn : 9 < n) (hc : ¬ n.Prime) :
    n ∣ doubleFactorial (n - 1) := by sorry
