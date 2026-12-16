import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.dichotomy {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ ∨
      ∀ x, (univ.filter (C.Adj x)).card ≤ n - 1 := by sorry
