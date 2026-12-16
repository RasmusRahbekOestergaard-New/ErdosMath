import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity
import Definitions.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.noCollision {A B : Finset ℤ} (hm : ∀ t : ℤ, #(B ∩ (A + {t})) ≤ 1) :
    #(A + B) = #A * #B := by sorry
