import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

/-- The weight `(log u)^j u^{-s}`. -/
noncomputable def logPowCpow (j : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ((Real.log u : ℝ) : ℂ) ^ j * (u : ℂ) ^ (-s)

section Main

variable {q : ℕ} [NeZero q]

/-- The antiderivative `u^{1-s}/(1-s)` of `u^{-s}`. -/
noncomputable def cpowPrim (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (1 - s) / (1 - s)

end Main

end ElliottHalberstam
