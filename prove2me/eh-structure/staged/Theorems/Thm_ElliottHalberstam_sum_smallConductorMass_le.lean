import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_smallConductorMass_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) * ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d := by sorry
