import Mathlib
import Definitions.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.sum_E_Icc_ge {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ q ∈ Icc 1 x, E x q := by sorry
