import Mathlib
import Definitions.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.degreeCentralization_eq_one_iff (hg : 3 ≤ Fintype.card V) :
    degreeCentralization G = 1 ↔ ∃ r, G = starGraph r := by sorry
