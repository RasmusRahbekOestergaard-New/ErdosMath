import Mathlib
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.norm_S_sub_major_le {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) (N : ℕ) (β : ℝ)
    {E : ℝ} (hE : ∀ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), ∀ m ≤ N,
      |psiMod m q b - m / q.totient| ≤ E) :
    ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
      q.totient * (E * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N := by sorry
