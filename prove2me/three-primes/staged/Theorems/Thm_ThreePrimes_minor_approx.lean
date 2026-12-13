import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.minor_approx {M N L P j : ℕ} (hj : j ∈ minor M N L P) (hL : 1 ≤ L) (hLN : L ≤ N) :
    ∃ a : ℤ, ∃ q : ℕ, P < q ∧ q * L ≤ N ∧ IsCoprime a q ∧
      |(j : ℝ) / M - a / q| ≤ 1 / (q : ℝ) ^ 2 := by sorry
