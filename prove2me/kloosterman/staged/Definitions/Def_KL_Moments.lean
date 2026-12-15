import Mathlib
import Definitions.Def_KL_Basic

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `N(q)`: the number of units `x₁, x₂, y₁, y₂` mod `q` with `x₁ + x₂ = y₁ + y₂` and
`x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹`. -/
noncomputable def fourCount (q : ℕ) [NeZero q] : ℕ :=
  (univ.filter fun st : ((ZMod q)ˣ × (ZMod q)ˣ) × ((ZMod q)ˣ × (ZMod q)ˣ) ↦
    (st.1.1 : ZMod q) + (st.1.2 : ZMod q) = (st.2.1 : ZMod q) + (st.2.2 : ZMod q) ∧
    ((st.1.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.1.2⁻¹ : (ZMod q)ˣ) : ZMod q) =
      ((st.2.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.2.2⁻¹ : (ZMod q)ˣ) : ZMod q)).card

section prime

variable {p : ℕ} [Fact p.Prime]

end prime

end Kloosterman
