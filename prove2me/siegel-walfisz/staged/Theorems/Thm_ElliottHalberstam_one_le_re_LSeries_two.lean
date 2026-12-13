import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.one_le_re_LSeries_two (a : ArithmeticFunction ℂ) (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) : 1 ≤ (LSeries ↗a 2).re := by sorry
