import Mathlib

open Finset

namespace ElliottHalberstam

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- The distance from `x` to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
