import Mathlib
import Definitions.Def_MilnorConjecture_MilnorK

open MilnorConjecture

theorem KTheoryExtra.symbol_update_mul {F : Type} [Field F] {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
    symbol (Function.update a i (x * y)) =
      symbol (Function.update a i x) + symbol (Function.update a i y) := by sorry
