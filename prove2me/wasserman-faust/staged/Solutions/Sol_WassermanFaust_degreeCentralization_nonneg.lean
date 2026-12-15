import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] [Nonempty V] in
theorem solution : 0 ≤ degreeCentralization G := by
  unfold degreeCentralization; positivity
