import Mathlib
import Definitions.Def_EH_LargeModuli
import Definitions.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_EPsi_le_master (x : ℝ) (Q : ℕ) {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U)
    (hV : 1 ≤ V) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        (∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d +
          (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V ⌊x⌋₊) +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by sorry
