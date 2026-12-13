import Mathlib
import Definitions.Def_EH_SmoothedSums
import Definitions.Def_TP_ThreePrimes_ZetaPole
import Definitions.Def_TP_ThreePrimes_ZetaLogSeries

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The coefficients `(Λ(n) − 1)(log n)^k`. -/
noncomputable def vmSubLog (k : ℕ) (n : ℕ) : ℂ := ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k

end ThreePrimes
