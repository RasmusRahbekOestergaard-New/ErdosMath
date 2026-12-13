import Mathlib
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n ≤ Real.log N := by sorry
