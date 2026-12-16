import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_characters {Q : ℕ} (hQ : 1 ≤ Q) (K₀ N₀ : ℤ) (K N : ℕ)
    (a b : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ *
            ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ ≤
      √(4 * K + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * N + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ m ∈ range K, ‖a m‖ ^ 2) * √(∑ n ∈ range N, ‖b n‖ ^ 2)) := by sorry
