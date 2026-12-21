import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5

theorem Erdos5.exists_cover (C z y w : ℕ) (hzy : z ≤ y) (hyw : y ≤ w)
    (hcount : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) : ℕ) : ℝ)
        * ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) ≤ ((Ioc y w).filter Nat.Prime).card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 (C * y), ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p] := by sorry
