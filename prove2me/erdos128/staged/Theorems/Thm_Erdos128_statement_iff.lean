import Mathlib
import Definitions.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.statement_iff :
    Statement ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DenseOnHalves G → ¬ G.CliqueFree 3 := by sorry
