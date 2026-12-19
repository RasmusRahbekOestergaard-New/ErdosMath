import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.exists_isDegeneracyOrdering_induce_finset {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by sorry
