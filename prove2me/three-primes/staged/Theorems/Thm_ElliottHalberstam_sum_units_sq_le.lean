import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_units_sq_le {q : ℕ} [NeZero q] (x : ℝ) :
    ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
            ‖psiChar x χ.primitiveCharacter‖ ^ 2 +
        2 * (∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n) ^ 2 := by sorry
