import Mathlib
import Definitions.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (σ θ : ℝ) :
    4 - 3 * σ < 4 - 3 * θ ↔ θ < σ := by constructor <;> intro h <;> linarith
