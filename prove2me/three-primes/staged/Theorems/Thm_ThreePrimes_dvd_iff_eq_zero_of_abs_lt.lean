import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.dvd_iff_eq_zero_of_abs_lt {M : ℕ} {k : ℤ} (hk : |k| < M) : (M : ℤ) ∣ k ↔ k = 0 := by sorry
