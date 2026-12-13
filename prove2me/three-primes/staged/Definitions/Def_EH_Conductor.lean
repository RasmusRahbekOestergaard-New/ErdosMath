import Mathlib
import Definitions.Def_EH_CharacterExpansion

open Finset

namespace ElliottHalberstam

/-- A character together with its level, as a dependent pair. -/
abbrev CharPair := Σ d : ℕ, DirichletCharacter ℂ d

/-- The conductor of `χ` and the primitive character inducing `χ`. -/
noncomputable def primitivePair {q : ℕ} (χ : DirichletCharacter ℂ q) : CharPair :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

end ElliottHalberstam
