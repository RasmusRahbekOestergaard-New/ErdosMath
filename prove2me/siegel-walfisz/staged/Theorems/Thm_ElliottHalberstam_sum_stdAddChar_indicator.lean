import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.sum_stdAddChar_indicator {k K : ℕ} (hk : k < P) (hK : K < P) :
    ∑ t : ZMod P, (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
        ZMod.stdAddChar (t * (k : ZMod P)) = if k ≤ K then (P : ℂ) else 0 := by sorry
