import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.LFunction_ofReal_im {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) : (LFunction χ σ).im = 0 := by sorry
