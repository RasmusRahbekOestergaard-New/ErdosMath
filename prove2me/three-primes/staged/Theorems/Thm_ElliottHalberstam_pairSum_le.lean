import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.pairSum_le {k X : ℕ} (hk : 2 ≤ k) (hkL : k ≤ Nat.log 2 X) {x : ℝ} (hx : (X : ℝ) ≤ x) :
    ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X), #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) ≤
      4 * x * (2 + Real.log x) ^ 2 := by sorry
