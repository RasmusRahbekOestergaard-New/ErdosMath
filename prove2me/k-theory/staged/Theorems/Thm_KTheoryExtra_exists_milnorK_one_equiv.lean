import Mathlib
import Definitions.Def_MilnorConjecture_MilnorK

open MilnorConjecture

theorem KTheoryExtra.exists_milnorK_one_equiv {F : Type} [Field F] :
    ∃ e : MilnorK F 1 ≃+ Additive Fˣ, ∀ x : Fˣ, e (symbol ![x]) = Additive.ofMul x := by sorry
