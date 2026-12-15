import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.complete_not_isContained_compl_cyc {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsContained (cyc (2 * n - 1))ᶜ := by sorry
