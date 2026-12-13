import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.decoupleConst_le : decoupleConst P ≤ 2 + Real.log P := by sorry
