import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.rigidity {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : #B = #A) (ha : 3 ≤ #A)
    (hnt : ∀ t : ℤ, B ≠ A + {t}) :
    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B) := by sorry
