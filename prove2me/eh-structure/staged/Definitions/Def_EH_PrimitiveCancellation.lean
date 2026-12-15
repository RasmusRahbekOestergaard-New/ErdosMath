import Mathlib
import Definitions.Def_EH_ThetaFormMore
import Definitions.Def_EH_Conductor
import Definitions.Def_EH_PartialSummation

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- The nonprincipal Fourier sum with each twisted ψ evaluated at its conductor.
The phase is still evaluated modulo q. -/
noncomputable def primitiveWave (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- Maximum over reduced residues, with the norm outside the character sum.
Set the unused q = 0 term to zero. -/
noncomputable def EPrimitive (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖primitiveWave x a‖ / (q.totient : ℝ)

/-- The cancellation required at a fixed level. -/
def PrimitiveCancellation (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam
