import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.exists_cherry_caseA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) {u : V}
    (hH2 : ∀ w : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by sorry
