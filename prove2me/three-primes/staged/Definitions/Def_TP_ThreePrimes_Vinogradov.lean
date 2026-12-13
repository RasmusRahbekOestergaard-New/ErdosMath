import Mathlib
import Definitions.Def_TP_ThreePrimes_TypeII

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- The type I quantity. -/
noncomputable def TI (q N U : ℕ) : ℝ :=
  (4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q + 8 * N / q * (1 + Real.log U)

/-- The type II quantity. -/
noncomputable def WII (q N U V : ℕ) : ℝ :=
  8 * N / q + 16 * N * (1 + Real.log (2 * q)) / U + 2 * N / V + 4 * q * (1 + Real.log (2 * q))

end ThreePrimes
