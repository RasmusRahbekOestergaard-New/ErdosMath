import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.eq_starGraph_of_sum_eq (hg : 3 ≤ Fintype.card V)
    (h : degreeSpread G = (Fintype.card V - 1) * (Fintype.card V - 2)) :
    ∃ r, G = starGraph r := by sorry
