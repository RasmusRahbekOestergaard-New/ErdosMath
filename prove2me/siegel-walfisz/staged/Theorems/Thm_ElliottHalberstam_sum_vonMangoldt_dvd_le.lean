import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with p ∣ n, Λ n ≤ Real.log N := by sorry
