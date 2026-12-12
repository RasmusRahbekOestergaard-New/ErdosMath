/-
The coefficients of the type II sums in Vaughan's identity.
-/
import ElliottHalberstam.TypeI

/-!
# Type II sums: the coefficients

The type II term of Vaughan's identity is `μ_{>U} * (Λ_{>V} * ζ)`.  Its second factor
`c = Λ_{>V} * ζ`, `c(k) = ∑_{e ∣ k, e > V} Λ(e)`, satisfies `0 ≤ c(k) ≤ log k`
(`high_vonMangoldt_mul_zeta_nonneg`, `high_vonMangoldt_mul_zeta_le`) and vanishes for `k ≤ V`
(`high_vonMangoldt_mul_zeta_eq_zero`).  Twisted by a character, the type II sum is the bilinear
form `∑_{d ≤ N} μ_{>U}(d) χ(d) ∑_{k ≤ N/d} c(k) χ(k)` (`sum_typeII_eq`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem high_vonMangoldt_mul_zeta_nonneg (V k : ℕ) :
    0 ≤ (high Λ V * (ζ : ArithmeticFunction ℝ)) k := by
  rw [coe_mul_zeta_apply]
  refine sum_nonneg fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem high_vonMangoldt_mul_zeta_le (V k : ℕ) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k ≤ Real.log k := by
  rw [coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem high_vonMangoldt_mul_zeta_eq_zero {V k : ℕ} (hk : k ≤ V) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k = 0 := by
  rw [coe_mul_zeta_apply]
  refine sum_eq_zero fun e he ↦ ?_
  have : e ≤ V := (Nat.divisor_le he).trans hk
  simp [this]

/-- The type II sum of Vaughan's identity as a bilinear form. -/
theorem sum_typeII_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (U V N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q)) *
        ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
          χ (k : ZMod q) := by
  rw [mul_assoc, sum_twist_mul]

end ElliottHalberstam
