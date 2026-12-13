import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

open Finset LSeries Filter Topology Nat
open ElliottHalberstam
theorem solution {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1) (n : ℕ) :
    0 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re ∧
      (n = 0 → a 1 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re) := by
  set f : ℕ → ℂ := fun n ↦ (a n : ℂ)
  have hsum : LSeriesSummable (logMul^[n] f) 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      rw [LSeries.absicssaOfAbsConv_logPowMul]
      exact lt_of_le_of_lt habs (by
        simp only [Complex.re_ofNat]; exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
  have hterm : ∀ m : ℕ, LSeries.term (logMul^[n] f) 2 m
      = (((if m = 0 then 0 else Real.log m ^ n * a m / (m : ℝ) ^ 2 : ℝ)) : ℂ) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [LSeries.term_of_ne_zero hm, logMul_iterate_apply, if_neg hm]
      push_cast
      rw [show ((2 : ℂ)) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hs : HasSum (fun m : ℕ ↦ (if m = 0 then 0 else Real.log m ^ n * a m / (m : ℝ) ^ 2 : ℝ))
      (LSeries (logMul^[n] f) 2).re := by
    have h := Complex.reCLM.hasSum hsum.hasSum
    convert h using 1
    · funext m
      simp [hterm m]
    · rfl
  have hnn : ∀ m : ℕ, 0 ≤ (if m = 0 then 0 else Real.log m ^ n * a m / (m : ℝ) ^ 2 : ℝ) := by
    intro m
    split_ifs with hm
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg m) n) (ha m))
        (by positivity)
  refine ⟨hs.nonneg hnn, fun hn ↦ ?_⟩
  have := le_hasSum hs 1 (fun j _ ↦ hnn j)
  subst hn
  simpa using this
