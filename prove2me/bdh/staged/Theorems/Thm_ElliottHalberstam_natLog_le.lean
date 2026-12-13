import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.natLog_le {X : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx : (X : ℝ) ≤ x) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log x := by sorry
