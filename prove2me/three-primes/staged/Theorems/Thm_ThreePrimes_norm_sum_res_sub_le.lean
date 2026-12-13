import Mathlib
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.norm_sum_res_sub_le (q : ℕ) (b : ℕ) (N : ℕ) (β : ℝ) {E : ℝ}
    (hE : ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ E) :
    ‖∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β‖ ≤ E * (1 + 2 * Real.pi * |β| * N) := by sorry
