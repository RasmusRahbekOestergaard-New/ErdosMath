import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.barbanDavenportHalberstam_range {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, x / Real.log x ^ A ≤ Q → (Q : ℝ) ≤ x →
      varianceBDH x Q ≤ C * (x * Q * Real.log x) := by sorry
