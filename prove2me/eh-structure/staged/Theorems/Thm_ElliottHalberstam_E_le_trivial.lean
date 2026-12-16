import Mathlib
import Definitions.Def_EH_ThetaFormMore
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.E_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by sorry
