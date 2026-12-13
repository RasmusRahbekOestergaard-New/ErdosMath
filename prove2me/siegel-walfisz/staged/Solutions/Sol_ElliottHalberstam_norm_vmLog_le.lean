import Mathlib
import Definitions.Def_EH_SmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
open ElliottHalberstam in
theorem solution (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmLog k χ n‖ ≤ Real.log n ^ (k + 1) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [vmLog, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_succ']
  calc ‖χ (n : ZMod q)‖ * Λ n * Real.log n ^ k ≤ 1 * Real.log n * Real.log n ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (χ.norm_le_one _)
          ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
          (by positivity)
    _ = Real.log n * Real.log n ^ k := by ring
