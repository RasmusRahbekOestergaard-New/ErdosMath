import Mathlib

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.card_class_le (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by sorry
