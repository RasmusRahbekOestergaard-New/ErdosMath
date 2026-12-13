/-
Elementary estimates used to pass from the explicit inequality to Bombieri–Vinogradov.
-/
import ElliottHalberstam.ThetaForm

/-!
# Elementary estimates for the final assembly

Bounds for `log₂`, `∑ 1/φ`, `ψ(V)` in terms of `L = log x` for `x > 2`, and the absorption of a
power saving: `L^k x^β ≤ C x / L^A` for `β < 1` (`absorb`).
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- `L^k x^β ≤ C x / L^A` for `x > 2`, `β < 1`, where `L = log x`. -/
theorem absorb (k : ℕ) {β A : ℝ} (hβ : β < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      Real.log x ^ k * x ^ β ≤ C * (x / Real.log x ^ A) := by
  obtain ⟨K, hK, hb⟩ := exists_polylog_le_rpow (B := (k : ℝ) + A) (δ := 1 - β)
    (by positivity) (by linarith)
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := hb x (by linarith)
  have h2 : Real.log x ^ ((k : ℝ) + A) ≤ (2 + Real.log x) ^ ((k : ℝ) + A) :=
    Real.rpow_le_rpow hL.le (by linarith) (by positivity)
  have h3 : Real.log x ^ ((k : ℝ) + A) = Real.log x ^ k * Real.log x ^ A := by
    rw [Real.rpow_add hL, Real.rpow_natCast]
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  have h4 : x ^ (1 - β) * x ^ β = x := by
    rw [← Real.rpow_add hx0]; simp
  rw [mul_div_assoc', le_div_iff₀ hLA]
  calc Real.log x ^ k * x ^ β * Real.log x ^ A
      = (Real.log x ^ k * Real.log x ^ A) * x ^ β := by ring
    _ ≤ (K * x ^ (1 - β)) * x ^ β := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg hx0.le β)
    _ = K * x := by rw [mul_assoc, h4]

/-- `log₂ M + 1 ≤ 3 log x` for natural `M ≤ x`, `x > 2`. -/
theorem natLog_add_one_le {x : ℝ} (hx : 2 < x) {M : ℕ} (hM : (M : ℝ) ≤ x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hl2 := two_thirds_le_log_two
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
  have h1 : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp; linarith
    · have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ M := by
        exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
      have := Real.log_le_log (by positivity) (hpow.trans hM)
      rwa [Real.log_pow] at this
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]

/-- `∑_{k ≤ Q} 1/φ(k) ≤ 8 (log x)²` for natural `Q ≤ x`, `x > 2`. -/
theorem sum_inv_totient_le_sq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ ≤ 8 * Real.log x ^ 2 := by
  have hl2 := two_thirds_le_log_two
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
  have h1 := natLog_add_one_le hx hQ
  push_cast at h1
  have h2 : 1 + Real.log (Q : ℝ) ≤ (5 / 2) * Real.log x := by
    rcases Nat.eq_zero_or_pos Q with rfl | hpos
    · simp; linarith
    · have := Real.log_le_log (by exact_mod_cast hpos) hQ
      linarith
  have h3 : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have := Real.log_natCast_nonneg Q; linarith
  calc ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹
      ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := sum_inv_totient_le Q
    _ ≤ (3 * Real.log x) * ((5 / 2) * Real.log x) :=
        mul_le_mul h1 h2 h3 (by linarith)
    _ ≤ 8 * Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x)]

/-- `ψ(V) ≤ V log V`. -/
theorem sum_vonMangoldt_le (V : ℕ) : ∑ e ∈ Ioc 0 V, Λ e ≤ V * Real.log V := by
  calc ∑ e ∈ Ioc 0 V, Λ e ≤ ∑ _e ∈ Ioc 0 V, Real.log V := by
        refine sum_le_sum fun e he ↦ vonMangoldt_le_log.trans ?_
        have he' := mem_Ioc.1 he
        exact Real.log_le_log (by exact_mod_cast he'.1) (by exact_mod_cast he'.2)
    _ = V * Real.log V := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

end ElliottHalberstam
