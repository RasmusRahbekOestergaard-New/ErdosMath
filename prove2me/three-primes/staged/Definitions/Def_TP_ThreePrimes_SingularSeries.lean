import Mathlib
import Definitions.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `d ↦ d [d ∣ N]`. -/
def gDiv (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0, by simp⟩

/-- `n ↦ φ(n)⁻³`. -/
noncomputable def invTot3 : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ((n.totient : ℝ) ^ 3)⁻¹, by simp⟩

/-- The summand `μ(q) c_q(N) φ(q)⁻³` of the singular series. -/
noncomputable def sF (N : ℕ) : ArithmeticFunction ℝ :=
  pmul (pmul (μ : ArithmeticFunction ℝ) (gDiv N * (μ : ArithmeticFunction ℝ))) invTot3

/-- The bound `p³/(p−1)⁴ ≤ b(p)` with `b(2) = 8`, `b(3) = 2`, `b(p) = 1` otherwise. -/
noncomputable def bnd (p : ℕ) : ℝ := if p = 2 then 8 else if p = 3 then 2 else 1

/-- The primes up to `P`. -/
def primesLE (P : ℕ) : Finset ℕ := (Icc 1 P).filter Nat.Prime

end ThreePrimes
