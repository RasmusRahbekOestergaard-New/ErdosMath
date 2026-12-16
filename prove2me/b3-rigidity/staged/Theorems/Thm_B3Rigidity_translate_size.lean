import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.translate_size {A : Finset ℤ} (h : B3Rigidity.IsB3 A) (t : ℤ) :
    #(A + (A + {t})) = #A * (#A + 1) / 2 := by sorry
