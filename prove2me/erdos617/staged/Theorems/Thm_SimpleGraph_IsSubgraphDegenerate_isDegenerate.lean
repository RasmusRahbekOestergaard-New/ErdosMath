import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.IsSubgraphDegenerate.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by sorry
