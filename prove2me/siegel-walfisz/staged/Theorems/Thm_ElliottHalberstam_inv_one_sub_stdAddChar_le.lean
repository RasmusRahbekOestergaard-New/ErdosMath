import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.inv_one_sub_stdAddChar_le {n : ℕ} (hn0 : 0 < n) (hnP : n < P) :
    ‖(1 - ZMod.stdAddChar (-(n : ZMod P)) : ℂ)⁻¹‖ / P ≤
      1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by sorry
