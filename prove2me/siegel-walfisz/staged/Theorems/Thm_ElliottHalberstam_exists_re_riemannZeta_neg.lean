import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_re_riemannZeta_neg {d : ℝ} (hd : 0 < d) :
    ∃ β : ℝ, 1 - d < β ∧ β < 1 ∧ (riemannZeta β).re < 0 := by sorry
