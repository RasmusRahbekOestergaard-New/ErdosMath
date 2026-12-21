import Mathlib

open Finset
open Classical

theorem Erdos5.abs_card_sub_le (d x : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ a r : ℕ, 0 < a → (∀ p ∈ s, Nat.Coprime a p) →
      |((#{n ∈ range x | n ≡ r [MOD a] ∧ ∀ p ∈ s, p ∣ n * (n + d)} : ℕ) : ℝ) -
          2 ^ #{p ∈ s | ¬ p ∣ d} * x / (a * ∏ p ∈ s, p)| ≤ 2 ^ #{p ∈ s | ¬ p ∣ d} := by sorry
