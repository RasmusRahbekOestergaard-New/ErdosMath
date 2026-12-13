import Mathlib
import Definitions.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.ram_eq_sum_divisors {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ram q n = ∑ d ∈ q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ n), (d : ℂ) * ((μ (q / d) : ℤ) : ℂ) := by sorry
