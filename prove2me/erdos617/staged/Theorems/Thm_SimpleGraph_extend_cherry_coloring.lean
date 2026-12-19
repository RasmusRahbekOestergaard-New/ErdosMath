import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.extend_cherry_coloring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by sorry
