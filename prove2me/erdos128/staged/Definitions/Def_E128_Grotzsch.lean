import Mathlib
import Definitions.Def_E128_StrongSlab

namespace Erdos128.Slab

open Finset

/-- The 20 edges of the Grötzsch graph. -/
def grotzschEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 4), (5, 1), (6, 0), (6, 2), (7, 1), (7, 3), (8, 2), (8, 4), (9, 3), (9, 0),
   (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- The Grötzsch graph. -/
def grotzsch : SimpleGraph (Fin 11) where
  Adj a b := (a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel grotzsch.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges))

/-- The outer cycle `u₀ … u₄`. -/
def outer (i : Fin 5) : Fin 11 := Fin.castLE (by norm_num : 5 ≤ 11) i

/-- The fold `u_i ↦ i`, `w_i ↦ i`, `z ↦ 0`. -/
def apexFold : Fin 11 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0]

end Erdos128.Slab
