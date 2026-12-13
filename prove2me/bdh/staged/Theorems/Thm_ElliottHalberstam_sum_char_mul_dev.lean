import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_char_mul_dev {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * ((psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient) =
      bdhCoeff x χ := by sorry
