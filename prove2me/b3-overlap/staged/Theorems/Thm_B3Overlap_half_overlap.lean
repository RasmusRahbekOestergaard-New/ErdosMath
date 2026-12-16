import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity
import Definitions.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.half_overlap {A : Finset ℤ} {k m : ℕ} (h : B3Rigidity.IsB3 A) (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m ≤ #A) :
    (∃ B : Finset ℤ, #B = m ∧ B3Overlap.MaxOverlap A B k ∧
      #(A + B) + m.choose 2 = #A * m + (m - k) * (k - 1)) ↔ m ≤ 2 * k := by sorry
