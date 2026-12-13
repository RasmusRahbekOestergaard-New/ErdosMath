import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes
theorem solution {M : ℕ} {k : ℤ} (hk : |k| < M) : (M : ℤ) ∣ k ↔ k = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exfalso
      rw [abs_mul] at hk
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      have hM : (0 : ℤ) ≤ |(M : ℤ)| := abs_nonneg _
      nlinarith [abs_of_nonneg (show (0 : ℤ) ≤ M by positivity)]
  · rintro rfl
    exact dvd_zero _
