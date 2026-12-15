import Mathlib

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- The Kloosterman sum `K(a, b; q) = ∑_{x ∈ (ℤ/q)ˣ} e((a x + b x⁻¹)/q)`. -/
noncomputable def kloosterman (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))

end Kloosterman
