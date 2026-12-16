import Mathlib
import Definitions.Def_EH_ExceptionalModuli

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Fourth powers of the worst residue errors on the exceptional moduli.
No hypothesis about the location of a maximising residue is imposed. -/
noncomputable def exceptionalFourth (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, E x q ^ 4

end ElliottHalberstam
