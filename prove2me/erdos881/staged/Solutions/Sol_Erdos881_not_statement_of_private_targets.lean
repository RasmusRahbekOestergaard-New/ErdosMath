import Mathlib
import Definitions.Def_E881_Basic
import Theorems.Thm_Erdos881_private_target_criterion

open Filter
open Erdos881
theorem solution
    (h : ∃ (k : ℕ) (A : Set ℕ), IsAsymptoticAddBasisOfOrder A k ∧
      ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ Statement := by
  obtain ⟨k, A, hA, hpriv⟩ := h
  intro hS
  obtain ⟨hmin, hno⟩ := private_target_criterion hA hpriv
  exact hno (hS k A hmin)
