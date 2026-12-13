import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_twist_mul_le (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ)
    {B : ℝ} (hB : ∀ K, ‖∑ m ∈ Ioc 0 K, (g m : ℂ) * χ (m : ZMod q)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q)‖ ≤ (∑ d ∈ Ioc 0 N, |f d|) * B := by sorry
