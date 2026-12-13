import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Complex Filter Topology LSeries

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

/-- `G(s) = (s − 1) ζ(s)`, with `G(1) = 1`. -/
noncomputable def zetaG : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

/-- `B(s) = −G'(s)/G(s) − (G(s) − 1)/(s − 1)`. -/
noncomputable def poleB (s : ℂ) : ℂ := -deriv zetaG s / zetaG s - dslope zetaG 1 s

/-- The zero-free set of `G`. -/
def zetaGU : Set ℂ := {s | zetaG s ≠ 0}

/-- The coefficients `Λ(n) − 1`. -/
noncomputable def vmSub : ℕ → ℂ := fun n ↦ (Λ n : ℂ) - 1

end ThreePrimes
