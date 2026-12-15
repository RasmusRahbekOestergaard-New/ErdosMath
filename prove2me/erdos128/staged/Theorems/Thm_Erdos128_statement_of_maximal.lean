import Mathlib
import Definitions.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.statement_of_maximal
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ H', G ≤ H' → H'.CliqueFree 3 → H' = G) → ¬ DenseOnHalves G) :
    Statement := by sorry
