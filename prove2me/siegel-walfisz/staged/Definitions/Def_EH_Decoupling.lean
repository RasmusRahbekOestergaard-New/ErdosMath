import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset

namespace ElliottHalberstam

section additive

variable {P : ℕ} [NeZero P]

/-- The cost of decoupling: `1 + (2/P) ∑_{t ≠ 0} 1/|1 − e(−t/P)|`. -/
noncomputable def decoupleConst (P : ℕ) [NeZero P] : ℝ :=
  1 + 2 * ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P

end additive

end ElliottHalberstam
