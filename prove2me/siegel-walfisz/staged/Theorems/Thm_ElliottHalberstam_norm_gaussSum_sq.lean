import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_gaussSum_sq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by sorry
