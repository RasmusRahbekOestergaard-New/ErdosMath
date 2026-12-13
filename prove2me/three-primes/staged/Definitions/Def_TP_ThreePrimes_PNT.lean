import Mathlib
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The weight `(log n)^{-k}`. -/
noncomputable def logInvPow (k : ℕ) (n : ℕ) : ℝ := (Real.log n ^ k)⁻¹

end ThreePrimes
