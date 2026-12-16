import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}

theorem Erdos1182.tree_dist_ne_of_adj (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by sorry
