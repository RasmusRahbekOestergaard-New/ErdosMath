import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.inv_totient_le {q : ℕ} (hq : 1 ≤ q) : ((q.totient : ℝ))⁻¹ ≤ 3 / √(q : ℝ) := by sorry
