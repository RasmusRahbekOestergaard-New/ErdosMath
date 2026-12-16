import Mathlib
import Definitions.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.degree_lt_of_denseOnHalves {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (hG : DenseOnHalves G) (v : V) :
    2 * G.degree v + 1 < Fintype.card V := by sorry
