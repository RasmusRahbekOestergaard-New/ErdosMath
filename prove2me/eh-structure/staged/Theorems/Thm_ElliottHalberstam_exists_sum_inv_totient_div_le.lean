import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.exists_sum_inv_totient_div_le :
    ∃ K : ℝ, ∀ Q : ℕ, ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k ≤ K := by sorry
