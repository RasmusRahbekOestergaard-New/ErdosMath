import Mathlib
import Definitions.Def_EH_Decoupling
import Definitions.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- The size of one dyadic block of the type II sum, uniformly in the block. -/
noncomputable def typeIIBlockBound (Q U V N : ℕ) : ℝ :=
  (2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
    (14 * N + 9 * Q * N / √(V : ℝ) + 8 * Q * N / √(U : ℝ) + 5 * (Q : ℝ) ^ 2 * √(N : ℝ)))

end ElliottHalberstam
