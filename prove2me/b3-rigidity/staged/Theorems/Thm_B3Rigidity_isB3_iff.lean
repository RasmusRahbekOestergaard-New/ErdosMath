import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.isB3_iff {A : Finset ℤ} : B3Rigidity.IsB3 A ↔
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      x + y + z = u + v + w → List.Perm [x,y,z] [u,v,w] := by sorry
