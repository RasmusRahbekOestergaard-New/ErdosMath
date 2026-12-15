import Mathlib
import Definitions.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_primitiveCancellation :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, θ < 1 → PrimitiveCancellation θ := by sorry
