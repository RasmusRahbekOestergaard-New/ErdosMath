import Mathlib
import Definitions.Def_MilnorConjecture_MilnorK

open MilnorConjecture

theorem KTheoryExtra.closure_range_symbol {F : Type} [Field F] (n : ℕ) :
    AddSubgroup.closure (Set.range (symbol : (Fin n → Fˣ) → MilnorK F n)) = ⊤ := by sorry
