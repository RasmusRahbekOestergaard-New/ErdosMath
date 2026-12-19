import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_isCutComp_of_not_connected [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by sorry
