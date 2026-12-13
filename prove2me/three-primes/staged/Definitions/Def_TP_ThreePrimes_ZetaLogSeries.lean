import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

/-- An antiderivative of `(log u)^j u^{-s}`. -/
noncomputable def logPrim (s : ℂ) : ℕ → ℝ → ℂ
  | 0, u => (u : ℂ) ^ (1 - s) / (1 - s)
  | j + 1, u => ((Real.log u : ℝ) : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) / (1 - s) -
      ((j + 1 : ℕ) : ℂ) / (1 - s) * logPrim s j u

end ThreePrimes
