import Mathlib

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_one_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ 1‖ ≤ C * (1 + Real.log q) ^ 2 := by sorry
