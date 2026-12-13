import Mathlib
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n ≤ q * Real.log N := by sorry
