import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5

theorem Erdos5.exists_composite_run (a : ℕ → ℕ) (w U : ℕ)
    (hcover : ∀ m ∈ Icc 1 U, ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p]) :
    ∃ N, w ≤ N ∧ N ≤ (w + 1) * primorial w ∧ ∀ m ∈ Icc 1 U, ¬ (N + m).Prime := by sorry
