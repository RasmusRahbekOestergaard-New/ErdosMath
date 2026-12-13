import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_typeI_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} {K : ℝ} (hK : 0 < K) (G : ℕ → ℝ)
    (hGN : ∀ m ∈ Ioc 0 U, G m ≤ K * (N / m)) (hGd : ∀ m ∈ Ioc 0 U, G m * distInt (α * m) ≤ K) :
    ∑ m ∈ Ioc 0 U, G m ≤
      K * ((4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q +
        8 * N / q * (1 + Real.log U)) := by sorry
