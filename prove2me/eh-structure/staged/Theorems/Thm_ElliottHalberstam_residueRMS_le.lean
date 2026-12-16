import Mathlib
import Definitions.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.residueRMS_le {x : ℝ} (hx : 2 < x) (D : ℕ) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    residueRMS x q ≤ 2 * (diagonalRoot x D q +
      (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by sorry
