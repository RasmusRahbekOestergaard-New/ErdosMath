import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.not_denseOnHalves_of_colorable_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ¬ DenseOnHalves G := by sorry
