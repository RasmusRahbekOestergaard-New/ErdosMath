import Mathlib
import Definitions.Def_E5_Rho

open Finset
open Erdos5
open Classical

theorem Erdos5.card_divisors_coprime_le (d : ℕ) (hd : d ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ((#{b ∈ m.divisors | ∀ p ∈ d.primeFactors, ¬ p ∣ b} : ℕ) : ℝ) ≤ rho d m := by sorry
