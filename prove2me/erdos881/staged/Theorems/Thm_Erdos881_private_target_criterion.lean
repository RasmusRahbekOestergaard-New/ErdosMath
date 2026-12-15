import Mathlib
import Definitions.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.private_target_criterion {A : Set ℕ} {k : ℕ} (hA : IsAsymptoticAddBasisOfOrder A k)
    (hpriv : ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ¬ ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by sorry
