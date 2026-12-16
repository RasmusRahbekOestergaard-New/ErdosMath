import Mathlib
import Definitions.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.order_one (A : Set ℕ) (hA : IsAsymptoticAddBasisOfOrder A 1) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) 2 := by sorry
