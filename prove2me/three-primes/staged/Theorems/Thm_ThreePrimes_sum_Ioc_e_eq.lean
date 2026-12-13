import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_Ioc_e_eq (a b : ℕ) (β : ℝ) :
    ∑ n ∈ Ioc a b, e (n * β) = e ((a + 1 : ℕ) * β) * ∑ k ∈ range (b - a), eC (k * β) := by sorry
