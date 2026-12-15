import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.not_good_of_host {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin (2 * n - 1))) (hH : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained H)
    (hG : ¬ G.IsContained Hᶜ) : ¬ IsTriangleGood G := by sorry
