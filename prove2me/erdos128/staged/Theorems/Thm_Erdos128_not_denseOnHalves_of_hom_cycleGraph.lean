import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.not_denseOnHalves_of_hom_cycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5) : ¬ DenseOnHalves G := by sorry
