import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_lowconv_le (U V m : ℕ) :
    |(low (μ : ArithmeticFunction ℝ) U * low Λ V) m| ≤ Real.log m := by sorry
