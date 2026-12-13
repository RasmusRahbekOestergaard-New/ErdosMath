import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
open scoped Classical

theorem ElliottHalberstam.sum_primitive_le (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      q.totient * ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q))‖ ^ 2 := by sorry
