import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- The Ramanujan sum `c_q(n) = ∑_{b < q, (b, q) = 1} e(nb/q)`. -/
noncomputable def ram (q : ℕ) (n : ℤ) : ℂ :=
  ∑ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), e (n * b / q)

end ThreePrimes
