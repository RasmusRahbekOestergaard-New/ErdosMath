import Mathlib
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

/-- `K₃(N) = #{(a, b, c) ∈ [1, N]³ : a + b + c = N}`. -/
noncomputable def K3 (N : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0

end ThreePrimes
