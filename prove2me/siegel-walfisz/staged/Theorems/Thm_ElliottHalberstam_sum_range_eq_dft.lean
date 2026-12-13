import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.sum_range_eq_dft (v : ℕ → ℂ) {K : ℕ} (hK : K < P) :
    ∑ k ∈ range (K + 1), v k =
      ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
        ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) := by sorry
