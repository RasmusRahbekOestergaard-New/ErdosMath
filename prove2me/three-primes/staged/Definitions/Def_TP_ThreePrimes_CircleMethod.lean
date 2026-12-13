import Mathlib

open Finset Complex ArithmeticFunction

namespace ThreePrimes

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * x)

/-- `S(N, α) = ∑_{1 ≤ n ≤ N} Λ(n) e(nα)`. -/
noncomputable def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (Λ n : ℂ) * e (n * α)

/-- `R(N) = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)`. -/
noncomputable def R (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
    if a + b + c = N then Λ a * Λ b * Λ c else 0

end ThreePrimes
