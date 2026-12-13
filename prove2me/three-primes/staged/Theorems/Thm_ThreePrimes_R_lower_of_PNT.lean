import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.R_lower_of_PNT (hPNT : PNTStatement) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N := by sorry
