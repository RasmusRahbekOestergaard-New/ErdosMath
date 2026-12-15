import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le_card {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q.primeFactors.card * Real.log N := by sorry
