import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.sharp {A : Finset ℤ} (h : B3Rigidity.IsB3 A) (ha : 3 ≤ #A) :
    ∃ B : Finset ℤ, #B = #A ∧ (∀ t : ℤ, B ≠ A + {t}) ∧
      #(A + B) = #A * (#A + 1) / 2 + #A - 2 := by sorry
