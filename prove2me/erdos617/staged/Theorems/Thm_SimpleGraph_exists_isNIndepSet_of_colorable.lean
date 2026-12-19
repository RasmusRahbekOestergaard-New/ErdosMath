import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_isNIndepSet_of_colorable [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by sorry
