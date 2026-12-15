import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.sum_maxDegree_sub_degree_le :
    degreeSpread G ≤ (Fintype.card V - 1) * (Fintype.card V - 2) := by sorry
