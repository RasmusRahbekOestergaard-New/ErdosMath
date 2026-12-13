import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_nat_pow_le {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2 ∧ (M : ℝ) ≤ 4 * Real.log (8 * B) + 2 := by sorry
