import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries
import Theorems.Thm_ThreePrimes_gDiv_mul_moebius_eq_ram

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem norm_ram_le (q : ℕ) (n : ℤ) : ‖ram q n‖ ≤ q.totient := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.totient_eq_card_coprime]
  apply le_of_eq
  congr 2
  ext b
  simp [Nat.coprime_comm]

end ThreePrimes
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem sF_apply (N q : ℕ) :
    sF N q = (μ q : ℝ) * (gDiv N * (μ : ArithmeticFunction ℝ)) q * ((q.totient : ℝ) ^ 3)⁻¹ := by
  simp [sF, pmul_apply, invTot3_apply]

theorem abs_gDiv_mul_moebius_le (N q : ℕ) :
    |(gDiv N * (μ : ArithmeticFunction ℝ)) q| ≤ q.totient := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have := norm_ram_le q (-(N : ℤ))
  rw [← gDiv_mul_moebius_eq_ram hq, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (N q : ℕ) : |sF N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by
  rw [sF_apply]
  have hμ : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hg := abs_gDiv_mul_moebius_le N q
  rcases Nat.eq_zero_or_pos q.totient with h0 | hpos
  · simp [h0]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast hpos
  rw [abs_mul, abs_mul, abs_inv, abs_of_pos (pow_pos hφ 3)]
  calc _ ≤ 1 * q.totient * ((q.totient : ℝ) ^ 3)⁻¹ := by gcongr
    _ = 1 / (q.totient : ℝ) ^ 2 := by field_simp
