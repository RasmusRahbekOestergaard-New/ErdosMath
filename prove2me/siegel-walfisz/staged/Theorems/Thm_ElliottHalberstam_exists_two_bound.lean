import Mathlib
import Definitions.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_two_bound :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * LFunction χ β).re ≤ 0 →
      1 - β ≤ C * (q : ℝ) ^ (8 * (1 - β)) * ‖LFunction χ 1‖ := by sorry
