import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Root mean square of the original discrepancy over the φ(q) reduced classes. -/
noncomputable def residueRMS (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    √((∑ a : (ZMod q)ˣ, (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2) /
      (q.totient : ℝ))

/-- Reduced residues whose error exceeds (log x)^B times the RMS. -/
noncomputable def exceptionalResidues (x B : ℝ) (q : ℕ) [NeZero q] : Finset (ZMod q)ˣ :=
  univ.filter fun a ↦ Real.log x ^ B * residueRMS x q <
    |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- Maximum error after zeroing the exceptional reduced residues. -/
noncomputable def trimmedError (x B : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, if a ∈ exceptionalResidues x B q then (0 : ℝ)
      else |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

end ElliottHalberstam
