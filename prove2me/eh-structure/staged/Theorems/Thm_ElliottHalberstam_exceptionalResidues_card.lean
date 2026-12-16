import Mathlib
import Definitions.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalResidues_card {x : ℝ} (hx : 2 < x) (B : ℝ) (q : ℕ) [NeZero q] :
    ((exceptionalResidues x B q).card : ℝ) * (Real.log x ^ B) ^ 2 ≤ q.totient := by sorry
