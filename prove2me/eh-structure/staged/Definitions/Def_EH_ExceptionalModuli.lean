import Mathlib
import Definitions.Def_EH_ThetaFormMore
import Definitions.Def_EH_SiegelTheorem

open Finset
open scoped Classical

namespace ElliottHalberstam

noncomputable def primeWindow (σ θ : ℝ) (x : ℕ) : Finset ℕ :=
  Ioc ⌊(x : ℝ) ^ σ⌋₊ ⌊(x : ℝ) ^ θ⌋₊

/-- Only use moduli above a level where Bombieri–Vinogradov is available. -/
def PrimeWindowBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ primeWindow σ θ x, E x q ≤ C * x / Real.log x ^ A

/-- An exceptional modulus has at least one large discrepancy in the sense
of the maximum E. The inequality is strict. -/
noncomputable def exceptionalModuli (σ θ A : ℝ) (x : ℕ) : Finset ℕ :=
  (primeWindow σ θ x).filter fun q ↦
    (x : ℝ) / Real.log x ^ (A + 2) < (q.totient : ℝ) * E x q

noncomputable def exceptionalWeight (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, (q.totient : ℝ)⁻¹

/-- A necessary and sufficient concentration condition, measured across moduli. -/
def ExceptionalWeightBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    exceptionalWeight σ θ A x ≤ C / Real.log x ^ A

end ElliottHalberstam
