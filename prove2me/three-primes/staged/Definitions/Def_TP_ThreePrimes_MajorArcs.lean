import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `T(N, β) = ∑_{n ≤ N} e(nβ)`. -/
noncomputable def T (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc 0 N, e (n * β)

end ThreePrimes
