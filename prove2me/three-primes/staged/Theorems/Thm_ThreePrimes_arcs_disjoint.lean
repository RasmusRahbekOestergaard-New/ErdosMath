import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.arcs_disjoint {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N) :
    (arcIdx P : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (arc M N L) := by sorry
