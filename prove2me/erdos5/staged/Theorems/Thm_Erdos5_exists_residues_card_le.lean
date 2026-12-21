import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5
open Classical

theorem Erdos5.exists_residues_card_le (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) (R : Finset ℕ) :
    ∃ a : ℕ → ℕ, ((R.filter fun m => ∀ p ∈ T, ¬ m ≡ a p [MOD p]).card : ℝ) ≤
      R.card * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by sorry
