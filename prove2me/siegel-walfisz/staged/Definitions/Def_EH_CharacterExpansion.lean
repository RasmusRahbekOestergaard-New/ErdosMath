import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_LargeSieveCharacters

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The twisted Chebyshev function `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`. -/
noncomputable def psiChar (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)

end ElliottHalberstam
