import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_isUnit_eq (g : ZMod q → ℝ) :
    ∑ j : ZMod q with IsUnit j, g j = ∑ b ∈ range q with Nat.Coprime b q, g (b : ZMod q) := by sorry
