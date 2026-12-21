import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5

theorem Erdos5.exists_assignment (R L : Finset ℕ) (h : R.card ≤ L.card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ R, ∃ p ∈ L, a p = m := by sorry
