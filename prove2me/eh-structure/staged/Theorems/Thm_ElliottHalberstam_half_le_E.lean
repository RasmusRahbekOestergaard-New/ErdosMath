import Mathlib
import Definitions.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.half_le_E {x q : ℕ} (hq : q.Prime) (hx : 2 ≤ x) (hqx : Nat.primeCounting x + 1 < q) :
    1 / 2 ≤ E x q := by sorry
