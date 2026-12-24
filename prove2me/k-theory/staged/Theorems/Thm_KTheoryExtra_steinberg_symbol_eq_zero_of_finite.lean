import Mathlib

theorem KTheoryExtra.steinberg_symbol_eq_zero_of_finite {F : Type*} [Field F] [Finite F] {A : Type*} [AddCommGroup A] (B : Fˣ → Fˣ → A)
    (hl : ∀ x y z, B (x * y) z = B x z + B y z) (hr : ∀ x y z, B x (y * z) = B x y + B x z)
    (hs : ∀ x y : Fˣ, (x : F) + y = 1 → B x y = 0) (x y : Fˣ) : B x y = 0 := by sorry
