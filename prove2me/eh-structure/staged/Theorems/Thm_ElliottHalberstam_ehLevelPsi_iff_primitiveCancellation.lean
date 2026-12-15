import Mathlib
import Definitions.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelPsi_iff_primitiveCancellation {θ : ℝ} (hθ : θ < 1) :
    EHLevelPsi θ ↔ PrimitiveCancellation θ := by sorry
