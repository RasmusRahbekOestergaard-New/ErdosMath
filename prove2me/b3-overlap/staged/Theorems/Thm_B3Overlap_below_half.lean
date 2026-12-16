import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.Def_B3Rigidity
import Definitions.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.below_half {A B : Finset ℤ} {k : ℕ} (h : B3Rigidity.IsB3 A) (hm : B3Overlap.MaxOverlap A B k) (hk : 2 ≤ k)
    (hsmall : 2 * k < #B) :
    #A * #B + (#B - k) * (k - 1) + (#B - k - 2) ≤ #(A + B) + B.card.choose 2 := by sorry
