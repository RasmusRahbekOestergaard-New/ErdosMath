import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.IsDegeneracyOrdering.colorable {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by sorry
