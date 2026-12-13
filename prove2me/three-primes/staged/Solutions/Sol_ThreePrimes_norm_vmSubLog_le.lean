import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmSubLog k n‖ ≤ (1 + Real.log n) ^ (k + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have hΛ : ‖(Λ n : ℂ) - 1‖ ≤ 1 + Real.log n := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_one, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  rw [vmSubLog, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    pow_succ']
  exact mul_le_mul hΛ (pow_le_pow_left₀ hlog (by linarith) k) (by positivity) (by linarith)
