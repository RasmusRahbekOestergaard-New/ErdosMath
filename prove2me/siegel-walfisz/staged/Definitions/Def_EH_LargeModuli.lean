import Mathlib
import Definitions.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical in
/-- `P_N(d) = ∑*_{χ mod d} |∑_{n ≤ N} Λ(n) χ(n)|`, the sum over the primitive characters mod `d`. -/
noncomputable def primSum (N d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod d)‖

/-- The bound for one dyadic block of moduli. -/
noncomputable def moduliBlockBound (D Q₁ U V N : ℕ) : ℝ :=
  4 * D * ∑ e ∈ Ioc 0 V, Λ e + 8 * (D : ℝ) ^ 2 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
    (Nat.log 2 N + 1 : ℕ) * ((2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
      (14 * N / Q₁ + 18 * N / √(V : ℝ) + 16 * N / √(U : ℝ) + 20 * D * √(N : ℝ))))

end ElliottHalberstam
