import Mathlib
import Definitions.Def_EH_CharacterDiagonal
import Theorems.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.Thm_ElliottHalberstam_sum_inv_totient_le_sq
import Theorems.Thm_ElliottHalberstam_primitiveEnergy_tail
import Theorems.Thm_ElliottHalberstam_sum_characterDiagonal_le

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem primitiveEnergy_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primitiveEnergy x d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem characterDiagonal_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ characterDiagonal x D q := by
  unfold characterDiagonal
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem diagonalRoot_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ diagonalRoot x D q :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) (D Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ^ 2 ≤
      192 * x * (Real.log x ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q)) := by
  let w := fun q : ℕ ↦ (q.totient : ℝ)⁻¹
  let f := fun q : ℕ ↦ w q * characterDiagonal x D q
  have hw (q) : 0 ≤ w q := by unfold w; positivity
  have hf (q) : 0 ≤ f q := mul_nonneg (hw _) (characterDiagonal_nonneg _ _ _)
  have hc : ∑ q ∈ Icc 1 Q, diagonalRoot x D q ≤
      √(∑ q ∈ Icc 1 Q, w q) * √(∑ q ∈ Icc 1 Q, f q) := by
    refine le_trans (le_of_eq ?_) (Real.sum_sqrt_mul_sqrt_le _ hw hf)
    refine sum_congr rfl fun q _ ↦ ?_
    unfold f
    rw [Real.sqrt_mul (hw q), ← mul_assoc, Real.mul_self_sqrt (hw q)]
    exact (inv_mul_eq_div _ _).symm
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h := pow_le_pow_left₀ (sum_nonneg fun q _ ↦ diagonalRoot_nonneg x D q) hc 2
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun q _ ↦ hw q),
    Real.sq_sqrt (sum_nonneg fun q _ ↦ hf q)] at h
  have hs : ∑ q ∈ Icc 1 Q, w q ≤ 8 * Real.log x ^ 2 := sum_inv_totient_le_sq hx hQ
  have ht := primitiveEnergy_tail hx (show 1 ≤ max 1 D from le_max_left _ _) Q
  have htail := ht.trans (mul_le_mul_of_nonneg_right (natLog_add_one_le hx hQ) (by positivity))
  have hm := (sum_characterDiagonal_le x D Q).trans
    (mul_le_mul hs htail (sum_nonneg fun d _ ↦
      mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)) (by positivity))
  exact h.trans ((mul_le_mul hs hm (sum_nonneg fun q _ ↦ hf q) (by positivity)).trans_eq (by ring))
