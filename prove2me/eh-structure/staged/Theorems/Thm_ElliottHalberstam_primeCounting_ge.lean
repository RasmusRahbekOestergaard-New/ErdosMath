import Mathlib
import Definitions.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.primeCounting_ge {n : ℕ} (hn : 18 ≤ n) :
    (n : ℝ) / (2 * Real.log n) ≤ Nat.primeCounting n := by sorry
