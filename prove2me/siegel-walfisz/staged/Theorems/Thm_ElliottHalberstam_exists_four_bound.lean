import Mathlib
import Definitions.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_four_bound :
    ∃ C > (0 : ℝ), ∀ (q1 : ℕ) [NeZero q1] (χ1 : DirichletCharacter ℂ q1) (q2 : ℕ) [NeZero q2]
      (χ2 : DirichletCharacter ℂ q2) (q3 : ℕ) [NeZero q3] (χ3 : DirichletCharacter ℂ q3),
      χ1 ≠ 1 → χ1 ^ 2 = 1 → χ2 ≠ 1 → χ2 ^ 2 = 1 → χ3 ≠ 1 → χ3 ^ 2 = 1 →
      (∀ n : ℕ, χ3 n = χ1 n * χ2 n) → (q3 : ℝ) ≤ q1 * q2 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → LFunction χ1 β = 0 →
      1 - β ≤ C * ((q1 : ℝ) * q2) ^ (16 * (1 - β))
        * (‖LFunction χ1 1‖ * ‖LFunction χ2 1‖ * ‖LFunction χ3 1‖) := by sorry
