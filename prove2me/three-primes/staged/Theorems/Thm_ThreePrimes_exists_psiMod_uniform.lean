import Mathlib
import Definitions.Def_TP_ThreePrimes_PsiBounds

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.exists_psiMod_uniform (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ C * N / Real.log N ^ A := by sorry
