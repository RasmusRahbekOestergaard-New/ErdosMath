import Mathlib
import Definitions.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.inv_totient_le {q : ℕ} (hq : 1 ≤ q) : ((q.totient : ℝ))⁻¹ ≤ 3 / √(q : ℝ) := by sorry
