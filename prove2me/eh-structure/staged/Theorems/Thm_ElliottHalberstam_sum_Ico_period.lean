import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_Ico_period (f : ZMod q → ℂ) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), f (n : ZMod q) = ∑ j : ZMod q, f j := by sorry
