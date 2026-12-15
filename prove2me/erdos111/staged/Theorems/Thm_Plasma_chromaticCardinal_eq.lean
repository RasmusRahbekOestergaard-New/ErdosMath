import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma

theorem Plasma.chromaticCardinal_eq {V : Type u} (G : SimpleGraph V) :
    chromaticCardinal G = FC.chromaticCardinal G := by sorry
