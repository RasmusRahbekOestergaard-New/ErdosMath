import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (a b : ℕ) (β : ℝ) :
    ∑ n ∈ Ioc a b, e (n * β) = e ((a + 1 : ℕ) * β) * ∑ k ∈ range (b - a), eC (k * β) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, mul_sum]
  have : b + 1 - (a + 1) = b - a := by omega
  rw [this]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← e_eq_eC, ← e_add]
  congr 1
  push_cast
  ring
