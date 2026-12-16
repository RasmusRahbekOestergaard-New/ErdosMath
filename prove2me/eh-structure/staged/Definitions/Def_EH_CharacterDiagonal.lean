import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- Energy at primitive modulus d. -/
noncomputable def primitiveEnergy (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

/-- The diagonal in the squared, unnormalised large-conductor wave. -/
noncomputable def characterDiagonal (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
      ‖psiChar x χ.primitiveCharacter‖ ^ 2

/-- Normalised square root, in the same units as ELarge. -/
noncomputable def diagonalRoot (x : ℝ) (D q : ℕ) : ℝ :=
  √(characterDiagonal x D q) / (q.totient : ℝ)

end ElliottHalberstam
