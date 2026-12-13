import Mathlib
import Definitions.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.LFunction_eq_zero_of_charProd_eq_one {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2} (hχ1 : χ1 ≠ 1)
    (hχ1sq : χ1 ^ 2 = 1) (hχ2 : χ2 ≠ 1) (h : charProd χ1 χ2 = 1) {β : ℝ} (hβ : 0 < β)
    (hz : LFunction χ1 β = 0) : LFunction χ2 β = 0 := by sorry
