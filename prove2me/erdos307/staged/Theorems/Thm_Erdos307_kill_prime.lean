import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.kill_prime {ℓ : ℕ} [Fact ℓ.Prime] {α M' : ℤ} (hdvd : (ℓ : ℤ) ∣ α)
    (hM : ¬ IsSquare (M' : ZMod ℓ)) (r : ℤ) : ¬ IsSquare (r * α + M') := by sorry
