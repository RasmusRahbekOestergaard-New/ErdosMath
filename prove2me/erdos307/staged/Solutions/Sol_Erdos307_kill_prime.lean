import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset
theorem solution {ℓ : ℕ} [Fact ℓ.Prime] {α M' : ℤ} (hdvd : (ℓ : ℤ) ∣ α)
    (hM : ¬ IsSquare (M' : ZMod ℓ)) (r : ℤ) : ¬ IsSquare (r * α + M') := by
  rintro ⟨x, hx⟩
  apply hM
  refine ⟨(x : ZMod ℓ), ?_⟩
  have hα : (α : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).2 hdvd
  have := congrArg (fun z : ℤ => (z : ZMod ℓ)) hx
  push_cast at this
  rw [hα, mul_zero, zero_add] at this
  exact this
