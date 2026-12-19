import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k := by sorry
