import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds
import Definitions.Def_EH_PerronKernel

open Finset MeasureTheory

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The coefficients `χ(n) Λ(n) (log n)^k`. -/
noncomputable def vmLog (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k

end ElliottHalberstam
