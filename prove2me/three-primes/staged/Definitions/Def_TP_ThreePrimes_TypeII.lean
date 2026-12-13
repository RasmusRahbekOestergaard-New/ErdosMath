import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ElliottHalberstam

namespace ThreePrimes

/-- The inner sum `∑_{M₁ < m ≤ M₂, mk ≤ N, mk' ≤ N} e(m(k − k')α)`. -/
noncomputable def innerII (α : ℝ) (N M₁ M₂ k k' : ℕ) : ℂ :=
  ∑ m ∈ (Ioc M₁ M₂).filter (fun m ↦ m * k ≤ N ∧ m * k' ≤ N),
    e (m * (α * ((k : ℝ) - k')))

end ThreePrimes
