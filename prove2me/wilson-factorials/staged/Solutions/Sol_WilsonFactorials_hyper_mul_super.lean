import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.Def_WilsonFactorials

open Nat Finset

theorem solution (n : ℕ) :
    WilsonFactorials.hyperFactorial n * superFactorial n = (n !) ^ (n + 1) := by
  induction n with
  | zero => simp [WilsonFactorials.hyperFactorial]
  | succ n ih =>
    have step : WilsonFactorials.hyperFactorial (n+1) = WilsonFactorials.hyperFactorial n * (n+1)^(n+1) :=
      prod_Icc_succ_top (by omega) _
    rw [step, superFactorial_succ, pow_succ _ (n + 1), factorial_succ, mul_pow]
    rw [← ih]
    ring
