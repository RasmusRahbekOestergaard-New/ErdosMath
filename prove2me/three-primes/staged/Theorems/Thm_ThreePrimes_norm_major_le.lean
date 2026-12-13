import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.norm_major_le {C A : ℝ} {N M L P : ℕ} (hN : 1 ≤ N)
    (hmaj : ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N)
    (hC : 0 ≤ C) {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) {j : ℕ} (hj : j ∈ arc M N L x) :
    ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤
      P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by sorry
