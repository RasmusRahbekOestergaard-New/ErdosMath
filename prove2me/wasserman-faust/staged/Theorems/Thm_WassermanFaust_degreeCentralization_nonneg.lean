import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] [Nonempty V] in

theorem WassermanFaust.degreeCentralization_nonneg : 0 ≤ degreeCentralization G := by sorry
