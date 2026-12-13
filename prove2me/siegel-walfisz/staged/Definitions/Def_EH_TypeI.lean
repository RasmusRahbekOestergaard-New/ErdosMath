import Mathlib
import Definitions.Def_EH_Vaughan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- The twist `n ↦ f(n) χ(n)` of an arithmetic function by a Dirichlet character. -/
noncomputable def twist (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℂ :=
  ⟨fun n ↦ (f n : ℂ) * χ (n : ZMod q), by simp⟩

@[simp] theorem twist_apply (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) (n : ℕ) :
    twist χ f n = (f n : ℂ) * χ (n : ZMod q) := rfl

end ElliottHalberstam
