import Mathlib
import Definitions.Def_EH_SiegelTheorem

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

/-- `V(x, Q) = ∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))²`. -/
noncomputable def varianceBDH (x : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with Nat.Coprime a q,
    (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2

/-- **The Barban–Davenport–Halberstam theorem**, as a statement: for every `A > 0` there is `C`
with `V(x, Q) ≤ C (x Q log x + x² / (log x)^A)` for all real `x > 2` and natural `Q ≤ x`. -/
def BarbanDavenportHalberstamStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, (Q : ℝ) ≤ x →
    varianceBDH x Q ≤ C * (x * Q * Real.log x + x ^ 2 / Real.log x ^ A)

/-- The coefficient `c_χ = ψ(x, χ) − [χ = χ₀] ψ(x)`. -/

noncomputable def bdhCoeff (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  psiChar x χ - if χ = 1 then (Chebyshev.psi x : ℂ) else 0

/-- The sum of `|ψ(x, χ)|²` over the primitive characters mod `d`. -/
noncomputable def primSq (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

end ElliottHalberstam
