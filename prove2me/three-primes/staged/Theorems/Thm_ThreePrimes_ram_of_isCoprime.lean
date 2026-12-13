import Mathlib
import Definitions.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.ram_of_isCoprime {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) :
    ram q a = ((μ q : ℤ) : ℂ) := by sorry
