import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity
import Definitions.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.second_size_iff {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : 5 ≤ #A) (hb : #B = #A) :
    #(A + B) = #A * (#A + 1) / 2 + #A - 2 ↔
      ∃ t : ℤ, ∃ b ∈ A, ∃ x ∉ A, B + {t} = insert x (A.erase b) ∧
        ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w := by sorry
