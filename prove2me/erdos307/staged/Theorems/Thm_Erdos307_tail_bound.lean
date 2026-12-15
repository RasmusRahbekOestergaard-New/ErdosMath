import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.tail_bound {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) {r : ℕ} (hr : r ∈ Q) :
    r * ∏ t ∈ Q.erase r, t = num P ∧ r ≤ num P := by sorry
