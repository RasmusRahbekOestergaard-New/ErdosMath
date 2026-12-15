import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_units_sq_eq {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖bdhCoeff x χ‖ ^ 2 := by sorry
