import Mathlib
import Definitions.Def_E1182_Basic
import Theorems.Thm_Erdos1182_big_nbhd

open Finset
open Erdos1182
theorem solution {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ ∨
      ∀ x, (univ.filter (C.Adj x)).card ≤ n - 1 := by
  by_cases h : ∃ x, n ≤ (univ.filter (C.Adj x)).card
  · obtain ⟨x, hx⟩ := h
    rcases big_nbhd C x hx G with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at h
    exact Or.inr (Or.inr fun x => by have := h x; lia)
