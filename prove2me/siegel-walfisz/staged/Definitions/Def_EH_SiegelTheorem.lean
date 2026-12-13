import Mathlib
import Definitions.Def_EH_SiegelApplication
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

/-- The character `χ₁ χ₂` modulo `q₁ q₂`. -/
noncomputable def charProd {q1 q2 : ℕ} (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) : DirichletCharacter ℂ (q1 * q2) :=
  changeLevel (Dvd.intro q2 rfl) χ1 * changeLevel (Dvd.intro_left q1 rfl) χ2

end ElliottHalberstam
