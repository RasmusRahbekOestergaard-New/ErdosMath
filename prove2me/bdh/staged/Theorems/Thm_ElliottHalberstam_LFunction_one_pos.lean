import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.LFunction_one_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ l > (0 : ℝ), LFunction χ 1 = (l : ℂ) := by sorry
