import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_conv_mul_weight (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * w n =
      ∑ m ∈ Ioc 0 N, (f m : ℂ) * ∑ k ∈ Ioc 0 (N / m), (g k : ℂ) * w (m * k) := by sorry
