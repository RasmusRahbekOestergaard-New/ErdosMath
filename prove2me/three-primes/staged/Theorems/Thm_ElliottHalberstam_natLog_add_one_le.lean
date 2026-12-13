import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.natLog_add_one_le {x : ℝ} (hx : 2 < x) {M : ℕ} (hM : (M : ℝ) ≤ x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by sorry
