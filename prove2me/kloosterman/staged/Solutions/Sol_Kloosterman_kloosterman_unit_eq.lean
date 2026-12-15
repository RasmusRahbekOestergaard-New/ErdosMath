import Mathlib
import Definitions.Def_KL_Basic

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `K(a u, b) = K(a, b u)` for a unit `u`. -/
theorem kloosterman_mul_unit (a b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (a * (u : ZMod q)) b = kloosterman a (b * (u : ZMod q)) := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  have h : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
  congr 1
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  linear_combination (-(b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) * h

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution (b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (u : ZMod q) b = kloosterman 1 (b * (u : ZMod q)) := by
  simpa using kloosterman_mul_unit 1 b u
