import Mathlib
import Definitions.Def_EH_LargeModuli

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.block_moduli_le {D U V : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤ moduliBlockBound D D U V N := by sorry
