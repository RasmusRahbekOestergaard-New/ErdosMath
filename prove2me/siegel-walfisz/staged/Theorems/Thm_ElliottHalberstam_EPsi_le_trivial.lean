import Mathlib
import Definitions.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.EPsi_le_trivial {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q) :
    EPsi x q ≤ (x / q + 1) * Real.log x + 3 * x * Real.log x / √(q : ℝ) := by sorry
