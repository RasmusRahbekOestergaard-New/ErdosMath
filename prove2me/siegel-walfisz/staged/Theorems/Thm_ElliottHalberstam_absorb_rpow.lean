import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.absorb_rpow {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → Real.log x ^ κ ≤ C * (x / Real.log x ^ A) := by sorry
