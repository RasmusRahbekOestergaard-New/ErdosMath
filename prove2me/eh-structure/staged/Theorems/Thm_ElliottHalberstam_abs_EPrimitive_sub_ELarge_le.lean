import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.abs_EPrimitive_sub_ELarge_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    |EPrimitive x q - ELarge x D q| ≤ smallConductorMass x D q := by sorry
