import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.big_nbhd {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] (x : W) {n : ℕ}
    (hx : n ≤ (univ.filter (C.Adj x)).card) (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by sorry
