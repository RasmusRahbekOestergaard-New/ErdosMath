import Mathlib
import Definitions.Def_EH_LargeModuli

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_large_moduli_le {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U) (hV : 1 ≤ V) (Q N : ℕ) :
    ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d ≤
      (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V N := by sorry
