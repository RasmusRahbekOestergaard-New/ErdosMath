import Mathlib
import Definitions.Def_EH_SmoothedSums

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The smoothed sum `∑_{n ≤ y} bₙ (1 − n/y)`. -/
noncomputable def smoothSum (b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)

end ElliottHalberstam
