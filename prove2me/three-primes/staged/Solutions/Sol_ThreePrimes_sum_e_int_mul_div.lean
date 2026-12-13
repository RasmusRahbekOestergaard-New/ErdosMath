import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes
theorem solution {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, e (k * j / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / M) with hζdef
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have he : ∀ j : ℕ, e (k * j / M) = (ζ ^ k) ^ j := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, hζdef, ← Complex.exp_int_mul, e]
    congr 1
    push_cast
    ring
  simp_rw [he]
  split_ifs with hdvd
  · rw [(hζ.zpow_eq_one_iff_dvd k).2 hdvd]
    simp
  · have hne : ζ ^ k ≠ 1 := fun h ↦ hdvd ((hζ.zpow_eq_one_iff_dvd k).1 h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow, sub_self, zero_div]
