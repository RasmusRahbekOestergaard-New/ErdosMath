import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.geom_stdAddChar {t : ZMod P} (ht : t ≠ 0) (K : ℕ) :
    ∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P))) =
      (1 - ZMod.stdAddChar (-(t * ((K + 1 : ℕ) : ZMod P)))) *
        (1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ := by sorry
