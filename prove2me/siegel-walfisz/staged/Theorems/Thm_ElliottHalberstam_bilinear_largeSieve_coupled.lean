import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_coupled {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) [NeZero P] (a b : ℕ → ℂ)
    (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
      decoupleConst P * (√(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2))) := by sorry
