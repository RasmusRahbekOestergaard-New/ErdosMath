import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.R_le_of_no_prime_triple (N : ℕ)
    (h : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N) :
    R N ≤ 3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N) * Real.log N ^ 3 := by sorry
