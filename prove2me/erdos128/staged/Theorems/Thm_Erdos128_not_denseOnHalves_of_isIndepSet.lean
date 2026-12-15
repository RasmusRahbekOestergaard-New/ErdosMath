import Mathlib
import Definitions.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.not_denseOnHalves_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) (hcard : 2 * s.ncard + 1 ≥ Fintype.card V) : ¬ DenseOnHalves G := by sorry
