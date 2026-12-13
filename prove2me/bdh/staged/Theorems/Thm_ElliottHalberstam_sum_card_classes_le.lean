import Mathlib

open Finset

theorem ElliottHalberstam.sum_card_classes_le {M : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f M) (Q : ℕ)
    (a : ∀ q : ℕ, ZMod q) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (#{m ∈ M | ((f m : ℕ) : ZMod q) = a q} : ℝ) ≤
      Q * (T + 1) + 2 * ((∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors : ℕ) : ℝ) / T := by sorry
