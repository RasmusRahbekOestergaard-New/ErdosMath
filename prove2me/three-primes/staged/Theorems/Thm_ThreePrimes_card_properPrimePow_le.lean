import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.card_properPrimePow_le (N : ℕ) :
    ((Icc 1 N).filter ProperPrimePow).card ≤ Nat.sqrt N * Nat.log 2 N := by sorry
