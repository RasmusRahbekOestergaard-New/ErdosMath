import Mathlib
import Definitions.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.not_statement_of_private_targets
    (h : ∃ (k : ℕ) (A : Set ℕ), IsAsymptoticAddBasisOfOrder A k ∧
      ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ Statement := by sorry
