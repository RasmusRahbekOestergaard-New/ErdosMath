import Mathlib
import Definitions.Def_EH_LargeModuli
import Definitions.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.primSum_small_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d ≤ d * EPsi x d := by sorry
