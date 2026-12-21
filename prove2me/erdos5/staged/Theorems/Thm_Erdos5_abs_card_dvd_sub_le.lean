import Mathlib

open Finset
open Classical

theorem Erdos5.abs_card_dvd_sub_le (d x m : ℕ) (hm : Squarefree m) :
    |((#{n ∈ range x | m ∣ n * (n + d)} : ℕ) : ℝ) -
        2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} * x / m| ≤ 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} := by sorry
