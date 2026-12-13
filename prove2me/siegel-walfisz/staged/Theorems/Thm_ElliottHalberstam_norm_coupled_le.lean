import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.norm_coupled_le (u v : ℕ → ℂ) (D : ℕ) (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ‖∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k‖ ≤
      ‖∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)‖ * ‖∑ k ∈ range P, v k‖ +
        ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P *
          (‖∑ d ∈ range D, u d‖ * ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖ +
            ‖∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))‖ *
              ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖) := by sorry
