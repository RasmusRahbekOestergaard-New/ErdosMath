import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}

theorem Erdos1182.tree_eq_of_adj_dist_lt (hT : T.IsTree) (r : V) {v w₁ w₂ : V} (h₁ : T.Adj v w₁)
    (h₂ : T.Adj v w₂) (hd₁ : T.dist r w₁ < T.dist r v) (hd₂ : T.dist r w₂ < T.dist r v) :
    w₁ = w₂ := by sorry
