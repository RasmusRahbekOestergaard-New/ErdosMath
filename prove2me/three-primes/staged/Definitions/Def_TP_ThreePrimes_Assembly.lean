import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

/-- `c(q) = μ(q)/φ(q)`. -/
noncomputable def cq (q : ℕ) : ℂ := ((μ q : ℤ) : ℂ) / q.totient

/-- `∑_{n ≤ N} Λ(n)²`. -/
noncomputable def Lambda2 (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n ^ 2

end ThreePrimes
