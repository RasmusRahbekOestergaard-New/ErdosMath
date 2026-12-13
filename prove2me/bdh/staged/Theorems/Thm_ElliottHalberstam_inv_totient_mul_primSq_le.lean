import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.inv_totient_mul_primSq_le {B C : ℝ}
    (hSW : ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiChar x χ‖ ≤ C * x / Real.log x ^ B)
    {x : ℝ} (hx : 2 < x) {d : ℕ} (hd : 2 ≤ d) (hdB : (d : ℝ) ≤ Real.log x ^ B) :
    ((d.totient : ℝ))⁻¹ * primSq x d ≤ (C * x / Real.log x ^ B) ^ 2 := by sorry
