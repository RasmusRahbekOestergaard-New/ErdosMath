import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.smallConductorWave_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖smallConductorWave x D a‖ / (q.totient : ℝ) ≤ smallConductorMass x D q := by sorry
