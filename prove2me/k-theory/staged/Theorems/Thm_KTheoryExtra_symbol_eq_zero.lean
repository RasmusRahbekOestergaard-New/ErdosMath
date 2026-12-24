import Mathlib
import Definitions.Def_MilnorConjecture_MilnorK

open MilnorConjecture

theorem KTheoryExtra.symbol_eq_zero {F : Type} [Field F] {n : ℕ} (a : Fin n → Fˣ) (i j : Fin n) (hij : (i : ℕ) + 1 = j)
    (h : (a i : F) + (a j : F) = 1) : symbol a = 0 := by sorry
