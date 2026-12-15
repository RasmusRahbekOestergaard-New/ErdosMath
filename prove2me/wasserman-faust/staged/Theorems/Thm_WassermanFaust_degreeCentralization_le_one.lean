import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.degreeCentralization_le_one : degreeCentralization G ≤ 1 := by sorry
