import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.not_isContained_compl_bip {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ¬ G.IsContained (bip n N)ᶜ := by sorry
