import Mathlib
import Definitions.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.norm_psiChar_one_sub_le (q : ℕ) (x : ℝ) :
    ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by sorry
