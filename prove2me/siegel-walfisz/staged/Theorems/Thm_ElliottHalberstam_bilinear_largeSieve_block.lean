import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_block {Q : ℕ} (hQ : 1 ≤ Q) {M : ℕ} (hM : 1 ≤ M) (N : ℕ)
    (α β : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), α d * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), β k * χ (k : ZMod q)‖ ≤
      (2 + Real.log ((N / M + 1 : ℕ) : ℝ)) *
        (√(4 * ((2 * M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          √(4 * ((N / M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          (√(∑ d ∈ Ioc M (2 * M), ‖α d‖ ^ 2) * √(∑ k ∈ Ioc 0 (N / M), ‖β k‖ ^ 2))) := by sorry
