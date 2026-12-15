import Mathlib
import Definitions.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.totient_mul_E_le_four {x q : ℕ} (hq : 1 ≤ q) (hqx : q ≤ x) :
    (q.totient : ℝ) * E x q ≤ 4 * x := by sorry
