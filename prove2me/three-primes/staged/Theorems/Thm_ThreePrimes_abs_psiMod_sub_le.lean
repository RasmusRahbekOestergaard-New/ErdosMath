import Mathlib
import Definitions.Def_TP_ThreePrimes_PsiBounds

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_psiMod_sub_le (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      |psiMod x q b - x / q.totient| ≤ C * x / Real.log x ^ A := by sorry
