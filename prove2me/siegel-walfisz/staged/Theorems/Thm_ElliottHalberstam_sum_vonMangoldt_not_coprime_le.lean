import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q * Real.log N := by sorry
