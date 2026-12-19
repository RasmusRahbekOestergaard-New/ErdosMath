import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.not_cut_of_minimal_isCutComp [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by sorry
