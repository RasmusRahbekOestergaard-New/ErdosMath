import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.tree_mem_ramseySet {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * n - 1 ∈ RamseySet T := by sorry
