import Mathlib
import Definitions.Def_EH_SmoothedSums

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.LSeriesSummable_vmLog (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (vmLog k χ) s := by sorry
