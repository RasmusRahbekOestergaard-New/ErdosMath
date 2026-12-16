import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_sieve {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Icc 1 Q, (d : ℝ) / d.totient * primitiveEnergy x d ≤
      (8 * x + 5 * (Q : ℝ) ^ 2) * (x * Real.log x ^ 2) := by sorry
