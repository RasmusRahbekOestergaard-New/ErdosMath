import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.gDiv_mul_moebius_eq_ram {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((gDiv N * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) = ram q (-(N : ℤ)) := by sorry
