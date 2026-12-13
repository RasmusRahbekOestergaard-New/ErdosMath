import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.gaussSum_mul_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {κ : Type*}
    (t : Finset κ) (a : κ → ℂ) (c : κ → ZMod q) :
    gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n)) =
      ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) := by sorry
