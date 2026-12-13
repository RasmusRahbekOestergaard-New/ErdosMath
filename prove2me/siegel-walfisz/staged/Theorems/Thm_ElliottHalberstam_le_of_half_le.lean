import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.le_of_half_le {d lam B : ℝ} (hd : 0 < d) (hd8 : d ≤ 1 / 8) (hlam : 0 ≤ lam)
    (hB : 1 ≤ B) {M : ℕ} (hM : (M : ℝ) ≤ 4 * Real.log (8 * B) + 2)
    (h : 1 / 2 ≤ lam * (1 / d + M * (1 + d) ^ M)) :
    d ≤ 12 * (8 * B) ^ (8 * d) * lam := by sorry
