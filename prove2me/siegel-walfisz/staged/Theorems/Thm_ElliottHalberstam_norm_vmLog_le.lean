import Mathlib
import Definitions.Def_EH_SmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt

theorem ElliottHalberstam.norm_vmLog_le (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmLog k χ n‖ ≤ Real.log n ^ (k + 1) := by sorry
