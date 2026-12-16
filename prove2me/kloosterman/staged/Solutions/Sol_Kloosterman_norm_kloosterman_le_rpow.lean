import Mathlib
import Definitions.Def_KL_Moments
import Theorems.Thm_Kloosterman_norm_kloosterman_pow_four_le_of_unit

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `K(a, b) = K(b, a)`. -/
theorem kloosterman_comm (a b : ZMod q) : kloosterman a b = kloosterman b a := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  simp [add_comm]

end Kloosterman
end

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

section prime

variable {p : ℕ} [Fact p.Prime]

/-- **Kloosterman's bound**, fourth-power form: for a prime `p` and `(a, b) ≠ (0, 0)`,
`|K(a, b; p)|⁴ ≤ 3 p³`. -/
theorem norm_kloosterman_pow_four_le {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  rcases h with ha | hb
  · exact norm_kloosterman_pow_four_le_of_unit (Units.mk0 a ha) b
  · rw [kloosterman_comm]
    exact norm_kloosterman_pow_four_le_of_unit (Units.mk0 b hb) a

end prime

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]
theorem solution {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h4 := norm_kloosterman_pow_four_le h
  have e : (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hp0]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [e]
  have : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  linarith
